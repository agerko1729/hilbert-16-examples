# Three readability passes

These were internal, AI-assisted editorial checks of the 52-page paper. The mathematical checks are recorded [separately](verification-log.txt). Neither process constitutes external peer review.

## 1. Follow the claim from the title to the conclusion

The starting materials separated existence and the upper bound. A reader could finish the construction without knowing why another cycle was impossible. The unified paper now opens with one theorem, a definition of what counts as a distinct orbit and a guide to the proof. Proposition 5 proves existence and uniqueness within the selected brackets. Lemma 6 and Propositions 7 and 9 exhaust the two regions. Section 18 closes the theorem. Corollary 11 deals separately with persistence.

The title, abstract and theorem apply “exactly 75” to the given field. The implication for Hilbert's number remains a lower bound. Section 20 identifies precisely which claims have Lean proofs.

## 2. Read the signs, ranges and geometric claims together

The first-order test applies to 59 cycles, including 44 inside the ellipse. Calling all 59 “exterior” obscured the later division into 60 inside the ellipse and 15 between the conics. The manuscript now distinguishes the order of the displacement from location. It uses a separate symbol for the rotation parameter, defines the cut and explains where a counterclockwise return runs backward in time.

The upper-bound proof spells out the shared endpoint signs, the three possible lobe selections at a saddle and the bounds in the gaps between brackets. Section 17 identifies why the middle central range has nine pairs. Section 18 gives the full stability sequences, including two adjacent attracting cycles in the lower nest of 11. The catalog orders every cycle by its section bracket and names its immediate parent.

## 3. Read the rendered paper and reproduce the source build

Two long file paths extended beyond the margin in the initial build. The text now directs readers to the proof-file table. The configuration diagram appears on page 2, and the proof of its nesting and stability fits on page 48. The caption distinguishes the schematic rings from the auxiliary geometry. The abstract makes the two cycles per central zero explicit.

All 52 pages were rendered and inspected. The final PDF has embedded fonts, no unresolved references and no overfull boxes. Both figures have vector artwork. The two source packages use identical TeX and figures. A clean pdfLaTeX build from the extracted arXiv ZIP, with a fixed build date, reproduced the PDF byte for byte. The 75-row catalog check passed.

The manuscript has no byline. Its provenance statement records AI use and the absence of human verification at deposit. No numerical radius is given for the neighborhood of persistence.
