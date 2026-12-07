/*
 * Runs a checker of proofs once, in a Web Worker: checkers/<name>.js and
 * <name>.wasm, built by scripts/build-checkers.sh.
 *
 * The page sends one message:
 *
 *   { name: 'ethos',
 *     module: WebAssembly.Module,                  // checkers/ethos.wasm, compiled by the page
 *     files: { '/proof.eo': '(include ...) ...' },
 *     args: ['--require-proof-of-false', '/proof.eo'] }
 *
 * and receives, in order:
 *
 *   { type: 'line', text: 'correct' }              // a line of output
 *   { type: 'done', exitCode: 0 }                  // the checker has ended
 *
 * A checker that aborts (Ethos does, on an error) ends with exit code 134.
 * Stopping a checker is terminating the worker.
 */
self.onmessage = function (event) {
  var job = event.data;
  var exitCode = null;
  function line(text) {
    self.postMessage({ type: 'line', text: text });
  }
  function done(code) {
    self.postMessage({ type: 'done', exitCode: code });
  }

  importScripts('checkers/' + job.name + '.js');
  createChecker({
    noInitialRun: true,
    print: line,
    printErr: line,
    onExit: function (code) {
      exitCode = code;
    },
    instantiateWasm: function (imports, success) {
      WebAssembly.instantiate(job.module, imports).then(
        function (instance) {
          success(instance, job.module);
        },
        function (error) {
          line(String(error)); // e.g. "LinkError: ..."
          done(134);
        },
      );
      return {};
    },
  }).then(
    function (checker) {
      for (var path in job.files) {
        checker.FS.writeFile(path, job.files[path]);
      }
      try {
        var code = checker.callMain(job.args);
        done(exitCode !== null ? exitCode : code);
      } catch (error) {
        if (error && error.name === 'ExitStatus') {
          done(error.status);
        } else {
          // An abort has printed "Aborted()" already.
          var message = String(error && error.message ? error.message : error);
          if (!/^Aborted/.test(message)) {
            line(message);
          }
          // The stack of a browser is smaller than that of a program (about 1 MB), and a page
          // cannot make it bigger. "too much recursion" is the message of Firefox.
          if (/Maximum call stack size exceeded|too much recursion/.test(message)) {
            line('The proof is too deep to check in your browser.');
          }
          done(134);
        }
      }
    },
    function (error) {
      line(String(error && error.message ? error.message : error));
      done(134);
    },
  );
};
