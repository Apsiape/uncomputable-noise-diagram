Undecidable phases at positive noise and positive temperature
One finite-range, finite-energy interaction on the square lattice, with temperature as its only input
Seth Douglas and Nidhal Mghirbi
Version 6.0.0, December 2026

Build from this directory with three passes:

pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex

No bibliography program, external images, installation or shell escape is
required. main.pdf is built from these sources. abstract.txt is the exact
LaTeX abstract.

Theorems A and C concern full-state forgetting versus nonconvergence for
positive-noise cellular automata on the line. A uses one rule and disjoint
halting-program windows; C uses a computable family at one fixed rate.
Theorem 1.5 makes A's halting alternative uniform on closed windows and
gives a doubled-offset rule with two stationary laws on the closure of the
nonhalting windows. Theorem B gives one finite-energy interaction on the
square lattice, with one DLR state and arbitrary-volume exponential weak
mixing on halting windows, and opposite translation-invariant ordered states
on nonhalting windows. Other temperatures are unclassified.

New in version 6.0.0:
- Theorem B' gives the same dichotomy for one interaction all of whose
  terms sit on nearest-neighbor bonds and take the values 0 and 1. Its
  proof uses error registers, which keep the model the space-time picture
  of a uniform-noise automaton. Proposition 10.4 shows that Theorem B holds
  without time blocking, with 2N^2 letters.
- Theorem 1.2: the pressure of the interaction of Theorem B is an explicit
  analytic function of the temperature, so heat measurements cannot see
  the phase; the spontaneous order parameter (uniform over boundary
  conditions), the zero-field large-deviation rate of the order parameter
  and the susceptibilities of periodic samples separate the halting windows
  from the others: no algorithm, given a rational inverse temperature in
  the windows, approximates the spontaneous order parameter to within less
  than 1/8, decides whether the zero-field rate is positive, or decides
  whether the periodic samples cluster uniformly in the size near zero
  field.
- Theorem 1.3: with independent, identically distributed couplings taking finitely many
  positive rational values, halting windows have exactly one translation-covariant quenched Gibbs state and the others at least two ordered
  ones (no quenched mixing rate is claimed); annealed couplings give the full
  dichotomy. Theorem 12.5 identifies the translation-covariant quenched
  states with the periodic Gibbs states of the clean model at the mean
  noise rate, for every automaton under uniform replacement. Uniqueness
  among all Gibbs measures of a frozen sample is not asserted.

Theorem D makes every finite rational magnet's EWM set relatively
effectively open in a positive rational window; in substance this follows
from the Dobrushin-Shlosman condition and the Martinelli-Olivieri-Schonmann
theorem, and the paper gives an explicit uniform enumeration. Corollary 1.4
shows that Theorem B attains this bound with the only polarity it allows.
Corollary 1.1 turns B and B' into undecidability, given the inverse
temperature, of exponential decay of correlations in all Gibbs states of one
fixed interaction; family-level answers at one fixed temperature were known.
E realizes every relatively effectively open set as the union of nested
actual EWM sets of a computable sequence, each ordered outside the target.
F realizes an explicitly given rational semialgebraic open diagram in an
exponential coordinate by one nearest-neighbor magnet, ordered on its
complement. Theorem 1.6 classifies finite unions of intervals as ergodicity
sets of one cellular automaton under uniform replacement: rational endpoints
on the square lattice and real algebraic endpoints on Z^4, with necessity of
the endpoint conditions at 0 and 1 in every dimension; these conditions are
known obstructions. Theorem statements A-F are retained verbatim from
versions 3.0.0 to 5.0.0.

The general single-magnet mixing-phase question remains open: an arbitrary
relatively effectively open EWM set with opposite translation-invariant
ordered states on its complement.

Theorems G, H and I of version 4.0.0, with their programs and certificates,
remain in that version: https://doi.org/10.5281/zenodo.24608702

Archive: https://doi.org/10.5281/zenodo.24147268

The archive root holds SHA256SUMS (every distributed file except the checksum
list itself), CITATION.cff and the licensing files.

Text and documentation: CC BY 4.0. See ../RIGHTS.md.

Programs: `python programs/numeric_checks.py` checks the explicit numerical claims of the material new
in version 5.0.0 in exact arithmetic (Python 3 standard library only); it prints each check and the
number passed.
