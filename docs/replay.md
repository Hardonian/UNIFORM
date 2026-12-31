# Replay a certificate locally

Select a uniform-cert-v1 JSON file or load the bundled example. The Rust
verifier runs in your browser. Verification checks certificate arithmetic.
The Lean kernel audit is a separate step.

<label for="cert">Certificate file</label>
<input id="cert" type="file" accept=".json">
<button type="button" id="example">Load example</button>
<button type="button" id="verify" disabled>Verify locally</button>
<pre id="report" role="status">Loading verifier…</pre>
<script type="module" src="replay.js"></script>
