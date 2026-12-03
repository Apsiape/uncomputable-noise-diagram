# Undecidability of symmetry breaking at low positive temperatures in one classical finite-range lattice model

*Temperature is the only input*

Seth Douglas and Nidhal Mghirbi. Preprint, version 7.0.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24147268) (all versions); version 7.0.0: [10.5281/zenodo.24775399](https://doi.org/10.5281/zenodo.24775399); version 6.0.0: [10.5281/zenodo.24713523](https://doi.org/10.5281/zenodo.24713523); version 5.0.0: [10.5281/zenodo.24665138](https://doi.org/10.5281/zenodo.24665138); version 4.0.0: [10.5281/zenodo.24608702](https://doi.org/10.5281/zenodo.24608702); version 3.0.0: [10.5281/zenodo.24569235](https://doi.org/10.5281/zenodo.24569235); version 2.1.0: [10.5281/zenodo.24408026](https://doi.org/10.5281/zenodo.24408026); version 2.0.0: [10.5281/zenodo.24352353](https://doi.org/10.5281/zenodo.24352353)

Versions 1.0.0 to 1.4.0 were titled *One noisy cellular automaton with an uncomputable noise diagram*; versions 2.0.0 to 3.0.0 were titled *An uncomputable noise diagram on the line and a finite-energy Gibbs diagram on the square lattice*. Version 4.0.0 was titled *Computability of noise, mixing and correlation diagrams: an uncomputable disorder line in a zero-field Ising crystal*. Versions 5.0.0 and 6.0.0 were titled *Undecidable phases at positive noise and positive temperature*, with the subtitles *One noisy cellular automaton on the line and one finite-energy lattice model on the square lattice* (5.0.0) and *One finite-range, finite-energy interaction on the square lattice, with temperature as its only input* (6.0.0).

## Abstract

We construct one classical translation-invariant interaction on the square lattice, with finite alphabet and range and terms of energy 0 or 1, and computable inverse-temperature windows, one per program, accumulating at zero temperature. Under the construction hypotheses of Theorem A, beyond a fixed index, the model has exactly one Gibbs state throughout the window of a halting program and at least two throughout that of a nonhalting one, including a spin-flip pair in which an on-site spin has opposite means of size at least 1/2. For rational inverse temperatures promised in such windows, deciding the phase is Turing equivalent to the halting problem. One lattice direction is the time of a cellular automaton that reads the program from its temperature-dependent noise and runs it in a self-correcting hierarchy after Gács. Fix a total-variation tolerance in (0, 1/2]. For programs halting after at least three steps, worst-start forgetting time and worst-boundary square radius have lower bounds exponential in the running time, and no total computable function of the rational inverse temperature bounds either on the promised halting windows. When the halted rank reaches the thermal rank, the logarithm of the time to the base of the clock period is that rank up to a bounded error; under further spatial hypotheses, that of the radius lies between the rank and 1.631 times it, up to bounded additive errors. The alternative holds on a relatively open set of equal-spectrum energy tables, with the exact spin-flip pair on its symmetric part; arbitrarily small symmetric changes on the same stencil can suppress the signed magnetization gap or create coexistence at all sufficiently low temperatures.

## Results

Theorem A: under its construction hypotheses, one interaction on the square lattice, with energies 0 and 1, has, for every program n >= n_1 (a fixed index), exactly one Gibbs state on the window of a halting program and, on the others, two translation-invariant Gibbs states in which an on-site spin has means at least 1/2 and at most -1/2, exchanged by its spin flip; the alternative holds on a relatively open set of equal-spectrum energy tables, which keep the model a noisy automaton. Corollary 2.1: deciding the phase at a rational inverse temperature promised to lie in the window of a program n >= n_1 is Turing equivalent to the halting problem. Theorem B: at a fixed tolerance 0 < theta <= 1/2, on halting windows of programs that halt after at least three steps, the forgetting time and the crossover radius of that model have lower bounds exponential in the running time of the program, and no total computable function of the rational inverse temperature bounds either on the promised halting windows; above the thermal rank the time exponent equals the halted rank and, under the spatial hypotheses of Theorem B(ii), the radius exponent is at most 1.631 times it, up to additive constants. Theorem S: small symmetric changes of the energies can remove the signed magnetization gap or produce coexistence. Theorem 2.2 (the automaton on the line), Corollary 2.3 (the blocked and doubled lattice model) and Theorem 2.4 (the running-time law for them) need only (I1)-(I5). Part IV states and proves the further results built on Corollary 2.3: the nearest-neighbor pair form (Theorem 14.1), decay of correlations (Corollary 14.2), heat and field measurements (Theorem 14.3), disorder (Theorems 14.4 and 18.10), effective openness (Theorem D, Corollary 14.5), the fixed-rate family (Theorem C) and closed windows (Theorem 14.6). Appendix D treats perturbations of the blocked and doubled model.

These are the result labels of version 7.0.0. Section 2 of the paper states Theorems A, B and S with every hypothesis, Section 2.6 gives the logical status of every numbered result, and Figure 3 shows on which results their proofs rest.

## Archive contents

- `paper/` holds the manuscript PDF, its LaTeX sources, the plain-text abstract, the build instructions ([paper/README.txt](paper/README.txt)), the changes from version 6.0.0 ([paper/RELEASE-NOTES.md](paper/RELEASE-NOTES.md)) and four Python programs in `paper/programs/`.
- `supplement/` is the finite-machine supplement of Section 6.7, which ships in this distribution from version 7.0.0 on. `supplement/LISTINGS/` lists the finite machines of the construction: the universal machine U by its full table, the guarded-command tables of the native rule, the packet layout, the repetition program, the evaluator program of 44,390 rows with its quotation, and the receiver table. The Node.js programs in `supplement/` generate the listings and evaluate the machines they describe, and `supplement/proofs/` holds the written proofs of the implementation lemmas (I1)-(I5) and of the private lemmas (I6)-(I8). [supplement/README.txt](supplement/README.txt) says what each file contains and how to run each program.
- The root holds citation metadata, licensing information and `SHA256SUMS`, the SHA-256 digest of every distributed file except the checksum list itself. Verify it from the archive root with `sha256sum -c SHA256SUMS`.

## Run the programs

From `paper/` (Python 3, standard library only):

```sh
python programs/numeric_checks.py
python programs/footprint.py
python programs/check_constants.py
python programs/toy_figure.py
```

- `numeric_checks.py` evaluates the explicit numerical claims of the material new in version 5.0.0, in rational arithmetic or by finite-precision decimal comparisons, one line per claim.
- `footprint.py` computes the protected footprint of Appendix B.3 (Table 13) from the declared stencils, a topological order of the call relation and the longest dependency path, and compares the footprint with the allowance 608 of Lemma 9.5(b).
- `check_constants.py` evaluates, in exact integer arithmetic at w = 10^10, scalar inequalities of the construction (Appendix A.1, Table 9), a clock envelope and a helper envelope; its output is `paper/programs/check_constants_output.txt`.
- `toy_figure.py` computes the toy history of Figure 4 (a noisy majority-of-three rule on a ring of 48 sites, 32 steps, noise rate 0.1, seed 1) and writes `fig-toy.tex`, which `main.tex` includes.

From `supplement/` (Node.js 24, no packages):

```sh
node universal-machine.mjs
node structural-tape.mjs
node compact-evaluator.mjs
node receiver-machine.mjs 10000000000 1000000 LISTINGS/receiver.rows.json
node proofs/audit.mjs --core
node check-tuple.mjs
node check-costs.mjs
```

- The first four commands generate the listings: the table of U (`LISTINGS/U.json`), the row format and the structural listing (`LISTINGS/typed-tape.json`, `LISTINGS/structural-tape.json`, `LISTINGS/structural-quote.hex`), the evaluator program and its quotation (`LISTINGS/compact-evaluator.json`, `LISTINGS/compact-quote.hex`), and the receiver table at w = 10^10 and n_0 = 10^6 (`LISTINGS/receiver.rows.json`). They rewrite these files byte for byte.
- `proofs/audit.mjs --core` decodes the listed bytes of the evaluator, compares them, row for row, with the instruction-level description that the written proofs in `supplement/proofs/` use, and compares the 42 geometry literals with their formulas.
- `check-tuple.mjs` computes the control graph of the evaluator and evaluates the integer inequalities of Appendix A.1 at w = 10^10; `check-costs.mjs` evaluates the receiver, stride, repetition and clock inequalities as integer comparisons.

[supplement/README.txt](supplement/README.txt) lists every file of the supplement, among them the tape machine and the direct evaluation of the native rule that these programs import, and the command that runs each of its programs.

## Build the paper

From `paper/`, run three pdfLaTeX passes:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

No bibliography program, external images or shell escape is required; every figure is drawn with TikZ. The tested engine is MiKTeX-pdfTeX 4.23 (MiKTeX 25.12). [Build instructions](paper/README.txt)

## Changes in version 7.0.0

The title and subtitle are new, and the finite-machine supplement now ships in `supplement/`. Theorem A of version 6.0.0 is now Theorem 2.2, its Theorem B is Corollary 2.3 and its Theorem B' is Theorem 14.1; its Corollaries 1.1 and 1.4 are now Corollaries 14.2 and 14.5, its Theorems 1.2, 1.3 and 1.5 are now Theorems 14.3, 14.4 and 14.6, and Theorems C and D keep their names. Theorems E and F and Theorem 1.6 of version 6.0.0 remain in that version. The full list of changes is in [paper/RELEASE-NOTES.md](paper/RELEASE-NOTES.md). New results:

- **Theorem A.** Under its construction hypotheses, one interaction on the square lattice, with energies 0 and 1 (the mismatch interaction of the wrapped rule of Section 7), has, for every program n >= n_1 (a fixed index), exactly one Gibbs state on the window of a halting program and, on the others, two translation-invariant Gibbs states in which an on-site spin has means at least 1/2 and at most -1/2, exchanged by an exact spin flip. No time blocking or doubling is needed. The alternative holds on a relatively open set of equal-spectrum tables, with the exact exchange on its symmetric part. Corollary 2.1: given a rational inverse temperature promised to lie in the window of a program n >= n_1, deciding the phase is Turing equivalent to the halting problem.
- **Theorem B.** For the model of Theorem A, at a fixed tolerance 0 < theta <= 1/2: running-time lower bounds for both the time to forget the initial state and the crossover radius of a square when tau(n) >= 3, and exponent bounds when K reaches the thermal rank. With K = n+1+tau(n) and Gamma the clock period, if tau(n) >= 3 the forgetting time is at least Gamma^(K-2)/4-2 and the radius at least Gamma^(K-2)/4-4; for K at least the thermal rank the forgetting time is Gamma^(K+O(1)) and, under the spatial hypotheses of Theorem B(ii), the radius is at most C_H (Gamma P)^K ln(2/theta). No total computable function of the rational inverse temperature bounds either on the promised halting windows. Theorem 2.4 gives the corresponding bounds, for 0 < theta < 1/2, for the construction without the stored sign.
- **Theorem S.** Stability and fragility: small symmetric changes can remove the signed magnetization gap (for a finite-range translation-invariant interaction with an R-invariant specification and an R-odd on-site observable d, a bond lambda d_0 d_(Le) bounds mu(d_0)^2 by B_Phi(e)/(2 lambda L) in every translation-invariant Gibbs state at every beta > 0, which a large enough L makes as small as desired; a cheaper wrong child on the original stencil, at every temperature, leaving |mu(d_0)| < 10^-3 in every translation-invariant Gibbs state) or produce coexistence (another cheaper wrong child, at all sufficiently low temperatures), and a coloured computer keeps the alternative on recalibrated windows.
- **Implementation lemmas.** The five implementation lemmas (I1)-(I5), on the functional correctness and resource bounds of the finite machines that the text specifies by description, are stated in Section 6.7 and proved by written arguments in the supplement's directory proofs/; the three private lemmas (I6)-(I8) of the stored-sign rule are proved there as well.

## Changes in version 6.0.0

The title is unchanged; the subtitle now names the scope of the new results. Theorems A-F and their proofs are unchanged. New results:

- Theorem B': the dichotomy of Theorem B for one interaction all of whose terms sit on nearest-neighbor bonds and take the values 0 and 1 (Section 10), and Proposition 10.4: the dichotomy without time blocking, with 2N^2 letters and order-parameter gap 1/8;
- Theorem 1.2: the pressure of the interaction of Theorem B is an explicit analytic function of the temperature, so heat cannot see the phase, while the spontaneous order parameter, the zero-field large-deviation rate of the order parameter and the susceptibilities of periodic samples separate the halting windows from the others (Section 11);
- Theorem 1.3: with independent, identically distributed couplings taking finitely many positive rational values, exactly one translation-covariant quenched Gibbs state on halting windows and at least two ordered ones on the others; annealed couplings give the full dichotomy (Section 12);
- Corollary 1.1 now also covers the pair interaction of Theorem B', and Lemma 9.2 is stated for a general gap.

Corollary 1.4, Theorem 1.5 and Theorem 1.6 are unchanged; they were numbered 1.2, 1.3 and 1.4 in version 5.0.0, and Sections 10-14 of that version are now Sections 13-17. The abstract and the introduction are rewritten for the new results, and the discussion and bibliography follow them.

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

Douglas, Seth, and Nidhal Mghirbi (2026). *Undecidability of symmetry breaking at low positive temperatures in one classical finite-range lattice model: temperature is the only input*. Version 7.0.0. [Archive DOI](https://doi.org/10.5281/zenodo.24147268) · [Citation metadata](CITATION.cff)

Paper and documentation are licensed under CC BY 4.0; the programs and the machine listings under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
