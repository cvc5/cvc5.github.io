/**
 * Runtime configuration. Edit this file on the server that hosts the app: no rebuild is needed.
 *
 * wasmUrl is the folder of cvc5.js and cvc5.wasm, which must come from the same build:
 *
 *   'cvc5/'                                     the copy in the app (default)
 *   'https://your-host/wasm/'                   another site (it must allow this page's origin)
 *
 * A page opened with ?wasm=http://localhost:8000/ uses that local folder instead.
 */
window.cvc5Environment = {
  wasmUrl: 'cvc5/',
};
