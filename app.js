const angle = document.querySelector('#angle');
const contour = document.querySelector('#contour');
const degrees = document.querySelector('#degrees');
const joint = document.querySelector('#joint');
const result = document.querySelector('#result');
const experiment = document.querySelector('.experiment');
const number = new Intl.NumberFormat('en-GB', { maximumFractionDigits: 2 });

function rotateContour() {
  const theta = angle.valueAsNumber;
  const aligned = theta === 0;
  // D = diag(4, 1/4), L = R diag(64, 16) Rᵀ. Only det(D + L) changes.
  const determinant = 1105 + 180 * Math.sin(theta * Math.PI / 180) ** 2;
  contour.setAttribute('transform', `rotate(${-theta} 132 72)`);
  degrees.value = `${theta}°`;
  angle.setAttribute('aria-valuetext', `${theta} degrees`);
  joint.textContent = number.format(determinant);
  experiment.classList.toggle('mismatch', !aligned);
  result.textContent = aligned
    ? 'All three tests pass. One stretch explains both measurements.'
    : `The joint test fails. ${joint.textContent} exceeds the required 1,105.`;
}

angle.closest('.controls').hidden = false;
angle.addEventListener('input', rotateContour);
rotateContour();

const copy = document.querySelector('#copy');
const bibtex = document.querySelector('#bibtex');
if (navigator.clipboard) {
  copy.hidden = false;
  copy.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(bibtex.textContent);
      copy.textContent = 'Copied';
    } catch {
      window.getSelection().selectAllChildren(bibtex);
      copy.textContent = 'Select and copy the citation';
    }
    setTimeout(() => { copy.textContent = 'Copy BibTeX'; }, 2500);
  });
}
