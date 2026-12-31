import init, {verify} from './uniform_scan.js';
const get = id => document.getElementById(id);
const report = get('report');
let raw = '';
async function load(source) {
  get('verify').disabled = true;
  try {
    raw = await source;
    get('verify').disabled = false;
    report.textContent = 'Ready to verify';
  } catch (err) {
    report.textContent = err.message;
  }
}
get('cert').onchange = e => {
  const file = e.target.files[0];
  if (file && file.size <= 1048576) load(file.text());
  else { get('verify').disabled = true; report.textContent = 'Select a file up to 1 MiB'; }
};
get('example').onclick = () => load(fetch('./example.json').then(r=>r.text()));
get('verify').onclick = async () => {
  try {
    await init();
    report.textContent = JSON.stringify(JSON.parse(verify(raw)), null, 2);
  } catch (err) { report.textContent = err.message; }
};
report.textContent = 'Choose a file or load the example.';
