/*
 * Runs cvc5 once, in a Web Worker, with cvc5.js and cvc5.wasm of a build of
 * cvc5: the one of scripts/build-wasm.sh by default, configured as cvc5-Wasm-gpl.zip
 * of a release of cvc5.
 * The two files must come from the same build.
 *
 * The page sends one message:
 *
 *   { module: WebAssembly.Module,      // cvc5.wasm, compiled by the page
 *     glue: 'https://you.github.io/app/cvc5/cvc5.js',
 *     file: 'input.smt2',              // or 'input.sy'
 *     code: '(set-logic QF_LIA) ...',
 *     args: ['--produce-models'] }
 *
 * and receives, in order:
 *
 *   { type: 'out', text: 'sat' }       // a line of standard output
 *   { type: 'err', text: '...' }       // a line of standard error
 *   { type: 'done', aborted: false }   // cvc5 has ended
 *
 * cvc5.js runs main as soon as it is loaded, with Module.arguments, so a
 * worker runs cvc5 once. Stopping cvc5 is terminating the worker.
 */
self.onmessage = function (event) {
  var job = event.data;
  var aborted = false;

  self.Module = {
    arguments: job.args.concat(['/' + job.file]),
    preRun: [
      function () {
        self.Module.FS.writeFile('/' + job.file, job.code);
        // Runs once main has returned: main runs right after preRun, in the same task.
        setTimeout(function () {
          self.postMessage({ type: 'done', aborted: aborted });
        }, 0);
      },
    ],
    print: function (text) {
      self.postMessage({ type: 'out', text: text });
    },
    printErr: function (text) {
      self.postMessage({ type: 'err', text: text });
    },
    onAbort: function (reason) {
      aborted = true;
      self.postMessage({ type: 'err', text: 'cvc5 stopped: ' + reason });
      self.postMessage({ type: 'done', aborted: true });
    },
    // Instantiating the module compiled by the page takes milliseconds;
    // compiling cvc5.wasm takes seconds.
    instantiateWasm: function (imports, success) {
      WebAssembly.instantiate(job.module, imports).then(
        function (instance) {
          success(instance, job.module);
        },
        // e.g. a LinkError: cvc5.js and cvc5.wasm of different builds
        function (error) {
          self.Module.onAbort(String(error));
        },
      );
      return {};
    },
  };
  // cvc5.js is built for web pages only (-sENVIRONMENT=web) and stops in a
  // worker. It tells them apart by these two globals, and uses nothing else
  // of a page, since the input is a file and the output goes to print.
  self.window = self;
  delete self.WorkerGlobalScope;
  importScripts(job.glue);
};
