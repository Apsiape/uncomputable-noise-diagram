# Undecidable phases at positive noise and positive temperature

*One noisy cellular automaton on the line and one finite-energy lattice model on the square lattice*

Seth Douglas and Nidhal Mghirbi. Preprint, version 5.0.0, November 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24147268) (all versions); version 5.0.0: [10.5281/zenodo.24665138](https://doi.org/10.5281/zenodo.24665138); version 4.0.0: [10.5281/zenodo.24608702](https://doi.org/10.5281/zenodo.24608702); version 3.0.0: [10.5281/zenodo.24569235](https://doi.org/10.5281/zenodo.24569235); version 2.1.0: [10.5281/zenodo.24408026](https://doi.org/10.5281/zenodo.24408026); version 2.0.0: [10.5281/zenodo.24352353](https://doi.org/10.5281/zenodo.24352353)

Versions 1.0.0 to 1.4.0 were titled *One noisy cellular automaton with an uncomputable noise diagram*; versions 2.0.0 to 3.0.0 were titled *An uncomputable noise diagram on the line and a finite-energy Gibbs diagram on the square lattice*. Version 4.0.0 was titled *Computability of noise, mixing and correlation diagrams: an uncomputable disorder line in a zero-field Ising crystal*.

## Abstract

Can the phase of one fixed classical system be undecidable at positive temperature or positive noise? We construct one finite-range lattice model on the square lattice, with finite energies and an exact two-fold symmetry, and a computable sequence of disjoint windows of temperatures, one for each program of a universal machine. In the window of a program that halts, the model has exactly one Gibbs state, and its specification has exponential weak spatial mixing in every finite volume; in the window of a program that runs forever, it has two translation-invariant ordered states exchanged by the symmetry. So no algorithm, given a rational temperature in the windows, decides the phase, and none decides whether every Gibbs state has exponentially decaying correlations. This answers, for one interaction with only its temperature varied, a question listed as open in a recent review; earlier finite-range constructions used families of interactions, hard constraints or at least four dimensions. The model is built from the space-time picture of one noisy cellular automaton on the line that reads its program from the noise rate: it forgets its initial state exponentially fast on every finite set of sites in the windows of halting programs, while in the others an internal clock keeps running, and the two ordered states differ in its phase. For this spatial mixing property, the undecidability reaches the computably enumerable ceiling: classical finite-size certificates enumerate exactly the rational temperatures with that property. The windows recede to zero noise and zero temperature, the local rule contains a fault-tolerant computer, and for finite range these dimensions are the smallest possible. We also determine exactly which finite unions of intervals with rational endpoints are the sets of noise rates at which one automaton on the square lattice forgets its initial state.

## Results

U is a fixed universal machine with inputs n = 0, 1, 2, ...

- **Theorem A (the line).** One finite-alphabet, translation-invariant, finite-range cellular automaton on Z has computable disjoint nonempty rational open noise windows I_n. At every uniform replacement rate in I_n, it is uniformly exponentially ergodic if U(n) halts; otherwise its laws from a specified initial law fail to converge weakly.
- **Theorem B (the square lattice).** One translation-invariant, finite-range interaction on Z^2 has a finite alphabet, anchored terms with energies in {0,1}, an exact fixed-point-free symmetry of its alphabet and an odd one-site observable M. On computable disjoint nonempty rational open inverse-temperature windows J_n, it has exactly one Dobrushin-Lanford-Ruelle measure, with exponential weak spatial mixing in arbitrary volumes, if U(n) halts; otherwise it has two translation-invariant Dobrushin-Lanford-Ruelle measures, exchanged by the symmetry, under which M has expectation at least 1/4 and at most -1/4, respectively. Nothing is asserted between the windows.
- **Corollary 1.1 (exponential decay of correlations).** At every inverse temperature in J_n, the interaction of Theorem B has exactly one Gibbs state, with exponential clustering of all local observables, if U(n) halts; if U(n) runs forever, it has a translation-invariant Gibbs state (the symmetric mixture of the two ordered states) in which a correlation of the odd observable does not tend to zero. So, given the inverse temperature, exponential decay of correlations in all Gibbs states is undecidable for this one interaction; the same holds along the computable family q_n times the interaction at inverse temperature one, and with rational Boltzmann weights. This answers, for one fixed interaction with the temperature as its only input, a version of the question in Section 5.1.4 of Perales-Eceiza, Cubitt, Gu, Pérez-García and Wolf, *Physics Reports* 1138 (2025). Family-level answers at one fixed temperature were given earlier by our thermal-decay preprint and by Sandhu. The corollary does not decide the behaviour of a selected thermal state or of each extremal state, and the interaction is not a nearest-neighbour pair interaction.
- **Theorem D (effective openness).** In substance this follows from the Dobrushin-Shlosman finite-size condition and the Martinelli-Olivieri-Schonmann theorem; the paper gives an explicit uniform enumeration. For every finite rational magnet on Z^2 (a translation-invariant finite-range interaction with a finite alphabet, rational energies, a fixed-point-free alphabet involution and an odd one-site observable) and every rational window 0 < a < b, the set of inverse temperatures in [a,b] with arbitrary-volume exponential weak spatial mixing is relatively effectively open, uniformly from the interaction table, its range and a, b.
- **Corollary 1.2 (the ceiling is attained).** For every translation-invariant finite-range interaction on Z^2 with rational energies and every computable sequence of positive rationals, the set of indices with exponential weak spatial mixing is computably enumerable (by Theorem D). For the interaction of Theorem B at rationals in its windows it is the halting set, so no such interaction has mixing exactly on the nonhalting indices.
- **Theorem C (a fixed rate on the line).** One positive rational replacement rate and a computable family of finite-alphabet radius-one cellular automata on Z have the same dichotomy: uniform exponential ergodicity on halting inputs and failure of weak convergence from a specified initial law on nonhalting inputs.
- **Theorem 1.3 (closed windows and two stationary laws).** Doubling every input offset of the automaton of Theorem A gives an automaton that attracts every initial law exactly where the original does. Both are uniformly exponentially ergodic on the closure of every halting window, with constants common to it, and the doubled automaton has two stationary laws at every rate in the closure of the union of the nonhalting windows. No multiplicity is asserted for the original automaton.
- **Theorem E (sequential realization).** Given rational 0 < a < b and an enumerator of a relatively effectively open W in [a,b], one can compute a sequence of finite rational magnets whose mixing sets are nested and have union W. Every stage has magnetic order with gap 3/8 at every inverse temperature outside W. The stages share one alphabet, involution and observable; their finite horizontal range may grow. Nothing is asserted for a stage between its own mixing set and W.
- **Theorem F (explicit semialgebraic diagrams).** Given rational 0 < a < b, an integer d >= 1 and an explicitly specified rational semialgebraic open set U, one can compute one finite rational nearest-neighbor magnet whose arbitrary-volume exponential-weak-mixing set in [a,b] is exactly the set of inverse temperatures with exp(-beta/d) in U, with magnetic order with gap 1/4 at every other inverse temperature in the window. At most three hidden line states per direction suffice; three can be necessary within ferromagnetic 65536-color Potts line decorations with identical matrices in both directions and exact periodic Perron weights.
- **Theorem 1.4 (finite attraction diagrams).** The two endpoint conditions are known obstructions (Marcovici-Sablik-Taati; Salo), and Marsan and Sablik realized every G_delta set containing 1 for perturbed continuous maps; this theorem is the finite-range cellular-automaton classification for finite interval lists. A finite union S of intervals in [0,1] with rational endpoints, each endpoint included or excluded as prescribed, is the set of rates at which some cellular automaton under uniform replacement attracts every initial law if and only if S contains a relative neighborhood of 1, and also one of 0 when 0 is in S. Every such S is realized on Z^2 by an automaton computable from the list, with a unique stationary law exactly on S and two stationary laws at every other rate. The same holds for real algebraic endpoints on Z^4. When 0 is in S the automaton can be chosen with its second iterate constant.

Whether one finite magnet realizes every relatively effectively open mixing set, with opposite order on its complement, remains open.

These are the exact theorem labels in the introduction, listed in its order. Theorem statements A-F are unchanged from versions 3.0.0 and 4.0.0.

## Archive contents

- `paper/` contains the manuscript PDF, the LaTeX sources, the plain-text abstract and build instructions. `paper/programs/numeric_checks.py` checks the explicit numerical claims of the new material in exact arithmetic; run `python programs/numeric_checks.py` from `paper/` (Python 3 standard library only). The programs for the explicit crystal remain in version 4.0.0.
- The root contains citation metadata, licensing information and `SHA256SUMS`, the SHA-256 digest of every distributed file except the checksum list itself. Verify it from the archive root with `sha256sum -c SHA256SUMS`.

## Build the paper

From `paper/`, run three pdfLaTeX passes:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

No bibliography program, external images or shell escape is required. The tested engine is MiKTeX-pdfTeX 4.23 (MiKTeX 25.12). [Build instructions](paper/README.txt)

## Changes in version 5.0.0

The paper returns to the question of versions 1.0.0 to 3.0.0: which phase diagrams can one fixed classical system have? The title now names the question. Theorems A-F and their proofs are unchanged. Theorems G, H and I, the hidden Markov proposition and the finite-data proposition remain in version 4.0.0 ([doi:10.5281/zenodo.24608702](https://doi.org/10.5281/zenodo.24608702)) and will appear in a separate paper, together with the programs and certificates for the explicit crystal. New results:

- Corollary 1.1: given the temperature, undecidability of exponential decay of correlations in all Gibbs states of the interaction of Theorem B, and along a computable family of translation-invariant classical interactions with rational energies or rational Boltzmann weights;
- Corollary 1.2: effective openness is attained by Theorem B, whose mixing side is necessarily its halting side;
- Theorem 1.3: closed-window uniform exponential ergodicity for the automaton of Theorem A, and a doubled-offset automaton with two stationary laws on the closure of the nonhalting windows;
- Theorem 1.4: the finite attraction diagrams with rational endpoints on Z^2 and real algebraic endpoints on Z^4, with necessity of the two endpoint conditions in every dimension.

The introduction is rewritten around the question: a one-page overview explains why the result matters, what it says and where its limits lie, before the formal statements. The discussion and bibliography follow the new scope.

## Changes in version 4.0.0

Theorem G adds exact response-sign diagrams and their uniqueness converse. Theorems H and I add sampled Ising decay-shape diagrams on a fixed nonplanar geometry and an explicit zero-field Ising crystal whose disorder line sits at a right-computably enumerable inverse temperature of halting degree, together with finite-data limits, a Boolean circuit identity certified on all inputs, and its exact thermal reduction. A new proposition proves exponential forgetting for positive line probabilistic cellular automata with a finite hidden Markov stationary row. The title changes to reflect the new results. Theorems A-F and their proofs are retained. The changes are listed in the paragraph Changes from version 3.0.0 at the end of the introduction.

## Changes in version 3.0.0

Theorems D-F add effective openness for finite rational magnets, sequential realization of every relatively effectively open set of inverse temperatures, and exact single-magnet realization of every explicitly specified rational semialgebraic open diagram in an exponential temperature coordinate. New lemmas prove the correlated local-alarm estimate and empty-sector ancestry used in Theorem E. Theorems A-C and their proofs are unchanged in substance. The changes are listed in the paragraph Changes from version 2.1.0 at the end of the introduction.

## Changes in version 2.1.0

Theorem B is strengthened: on nonhalting windows the interaction now has two translation-invariant Gibbs measures exchanged by an exact symmetry, with an odd one-site order parameter, and on halting windows the unique Gibbs measure has exponential weak spatial mixing. The interaction is obtained from the space-time interaction of version 2.0.0, which keeps its dichotomy, by blocking with the clock period and doubling. The clock lemma is stated at every site, and several proofs now state hypotheses, regions and margins that version 2.0.0 left implicit. Theorems A and C, all parameters and all existing theorem and lemma numbers are unchanged; Lemmas 7.2 and 7.3 are new. The changes are listed in the paragraph Changes from version 2.0.0 at the end of the introduction.

## Changes in version 2.0.0

A new one-dimensional construction proves the noise diagram for a cellular automaton on the line (Theorem A), a finite-energy Gibbs diagram on the square lattice (Theorem B), and the fixed-rate family on the line (Theorem C). The earlier cellular-automaton constructions on Z^3 through Z^6, their Gibbs constructions on Z^4 through Z^7, and the Lean-checked core and appendix remain in [version 1.4.0](https://doi.org/10.5281/zenodo.24204195). This distribution carries no Lean appendix or Lean library.

## Citation and license

Douglas, Seth, and Nidhal Mghirbi (2026). *Undecidable phases at positive noise and positive temperature: one noisy cellular automaton on the line and one finite-energy lattice model on the square lattice*. Version 5.0.0. [Archive DOI](https://doi.org/10.5281/zenodo.24147268) · [Citation metadata](CITATION.cff)

Paper and documentation are licensed under CC BY 4.0; the program under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
