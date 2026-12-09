import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators

/-- The Gibbs population at inverse temperature `β`. -/
noncomputable def annealingGibbs {N : ℕ} (E : Fin N → ℝ) (β : ℝ) (i : Fin N) : ℝ :=
  Real.exp (-(β * E i)) / ∑ j, Real.exp (-(β * E j))

/-- Eq. (32), with the destination index first. -/
noncomputable def glauberAcceptance {N : ℕ} (E : Fin N → ℝ) (β : ℝ)
    (i j : Fin N) : ℝ :=
  annealingGibbs E β i / (annealingGibbs E β i + annealingGibbs E β j)

/-- Eq. (31) for a neighbourhood of common size `d`. -/
noncomputable def glauberTransition {N : ℕ} (neighbours : Fin N → Finset (Fin N))
    (d : ℕ) (E : Fin N → ℝ) (β : ℝ) (i j : Fin N) : ℝ :=
  if i = j then
    1 - ∑ l ∈ neighbours j, glauberAcceptance E β l j / (d : ℝ)
  else if i ∈ neighbours j then
    glauberAcceptance E β i j / (d : ℝ)
  else
    0

/-- Eq. (33), using the next inverse temperature and the current population. -/
noncomputable def annealingActivity {N : ℕ} (neighbours : Fin N → Finset (Fin N))
    (d : ℕ) (E : Fin N → ℝ) (βNext : ℝ) (p : Fin N → ℝ) : ℝ :=
  ∑ j, ∑ i ∈ Finset.univ.erase j, glauberTransition neighbours d E βNext i j * p j

/-- Eq. (39). Evaluating activity at `κ` uses `β (κ + 1)` by Eq. (33). -/
def wishpool_target_prop : Prop :=
  ∀ (N d κ : ℕ) (neighbours : Fin N → Finset (Fin N)) (E : Fin N → ℝ)
    (β : ℕ → ℝ) (p : ℕ → Fin N → ℝ),
    0 < N →
    0 < d →
    (∀ j, (neighbours j).card = d ∧ j ∉ neighbours j) →
    (∀ i j, i ∈ neighbours j ↔ j ∈ neighbours i) →
    0 < β 0 →
    (∀ t ≤ κ, β t < β (t + 1)) →
    (∀ t ≤ κ, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1) →
    p 0 = annealingGibbs E (β 0) →
    (∀ t < κ, ∀ i,
      p (t + 1) i = ∑ j, glauberTransition neighbours d E (β (t + 1)) i j * p t j) →
    ∀ k ≤ κ, annealingActivity neighbours d E (β (k + 1)) (p k) ≤ (1 / 2 : ℝ)
