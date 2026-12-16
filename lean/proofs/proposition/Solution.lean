import Target
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators

private def counterexampleNeighbors (i : Fin 8) : Finset (Fin 8) :=
  match i.val with
  | 0 => {2, 3, 4}
  | 1 => {2, 3, 5}
  | 2 => {0, 1, 3}
  | 3 => {0, 1, 2}
  | 4 => {0, 6, 7}
  | 5 => {1, 6, 7}
  | 6 => {4, 5, 7}
  | _ => {4, 5, 6}

private def counterexamplePowers (i : Fin 8) : ℕ :=
  match i.val with
  | 0 | 1 => 11
  | 2 | 3 => 12
  | 4 | 5 => 1
  | _ => 0

private def counterexampleEnergy (i : Fin 8) : ℝ :=
  -(counterexamplePowers i : ℝ)

private def counterexampleBase (t : ℕ) : ℚ :=
  if t = 0 then 1001 / 1000 else if t = 1 then 21 / 20 else 10

private noncomputable def counterexampleBeta (t : ℕ) : ℝ :=
  Real.log (counterexampleBase t : ℝ)

private def counterexampleWeight (q : ℚ) (i : Fin 8) : ℚ :=
  q ^ counterexamplePowers i

private def counterexampleGibbs (q : ℚ) (i : Fin 8) : ℚ :=
  counterexampleWeight q i / ∑ j, counterexampleWeight q j

private def counterexampleAcceptance (q : ℚ) (i j : Fin 8) : ℚ :=
  counterexampleGibbs q i / (counterexampleGibbs q i + counterexampleGibbs q j)

private def counterexampleTransition (q : ℚ) (i j : Fin 8) : ℚ :=
  if i = j then
    1 - ∑ l ∈ counterexampleNeighbors j, counterexampleAcceptance q l j / 3
  else if i ∈ counterexampleNeighbors j then counterexampleAcceptance q i j / 3
  else 0

private def counterexamplePopulation (t : ℕ) (i : Fin 8) : ℚ :=
  if t = 0 then counterexampleGibbs (counterexampleBase 0) i
  else ∑ j, counterexampleTransition (counterexampleBase 1) i j *
    counterexampleGibbs (counterexampleBase 0) j

private def counterexampleActivity : ℚ :=
  ∑ j, ∑ i ∈ Finset.univ.erase j, counterexampleTransition (counterexampleBase 2) i j *
    counterexamplePopulation 1 j

private theorem counterexample_weight_cast (q : ℚ) (hq : 0 < (q : ℝ)) (i : Fin 8) :
    Real.exp (-(Real.log (q : ℝ) * counterexampleEnergy i)) =
      (counterexampleWeight q i : ℝ) := by
  unfold counterexampleEnergy counterexampleWeight
  rw [show -(Real.log (q : ℝ) * -(counterexamplePowers i : ℝ)) =
      (counterexamplePowers i : ℝ) * Real.log (q : ℝ) by ring,
    Real.exp_nat_mul, Real.exp_log hq, Rat.cast_pow]

private theorem counterexample_gibbs_cast (q : ℚ) (hq : 0 < (q : ℝ)) (i : Fin 8) :
    annealingGibbs counterexampleEnergy (Real.log (q : ℝ)) i = (counterexampleGibbs q i : ℝ) := by
  unfold annealingGibbs counterexampleGibbs
  simp only [counterexample_weight_cast q hq, Rat.cast_div, Rat.cast_sum]

private theorem counterexample_transition_cast (q : ℚ) (hq : 0 < (q : ℝ)) (i j : Fin 8) :
    glauberTransition counterexampleNeighbors 3 counterexampleEnergy (Real.log (q : ℝ)) i j =
      (counterexampleTransition q i j : ℝ) := by
  have ha (x y : Fin 8) :
      glauberAcceptance counterexampleEnergy (Real.log (q : ℝ)) x y =
        (counterexampleAcceptance q x y : ℝ) := by
    unfold glauberAcceptance counterexampleAcceptance
    simp only [counterexample_gibbs_cast q hq, Rat.cast_div, Rat.cast_add]
  unfold glauberTransition counterexampleTransition
  split
  · simp only [ha, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat,
      Nat.cast_ofNat]
  · split
    · simp only [ha, Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat]
    · exact Rat.cast_zero.symm

private theorem counterexample_initial_nonneg (i : Fin 8) :
    0 ≤ counterexamplePopulation 0 i := by
  fin_cases i <;> decide +kernel

private theorem counterexample_updated_nonneg (i : Fin 8) :
    0 ≤ counterexamplePopulation 1 i := by
  fin_cases i <;> decide +kernel

private theorem counterexample_initial_mass :
    (∑ i, counterexamplePopulation 0 i) = 1 := by decide +kernel

private theorem counterexample_updated_mass :
    (∑ i, counterexamplePopulation 1 i) = 1 := by decide +kernel

private theorem counterexample_activity_exceeds_half :
    (1 / 2 : ℚ) < counterexampleActivity := by decide +kernel

private theorem counterexample_base_pos (t : ℕ) : 0 < (counterexampleBase t : ℝ) := by
  have hq : 0 < counterexampleBase t := by
    unfold counterexampleBase
    split
    · norm_num
    · split <;> norm_num
  exact_mod_cast hq

private theorem counterexample_beta_rises (t : ℕ) (ht : t ≤ 1) :
    counterexampleBeta t < counterexampleBeta (t + 1) := by
  have h : t = 0 ∨ t = 1 := by omega
  rcases h with rfl | rfl
  · apply Real.strictMonoOn_log <;> norm_num [counterexampleBeta, counterexampleBase]
  · apply Real.strictMonoOn_log <;> norm_num [counterexampleBeta, counterexampleBase]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let p : ℕ → Fin 8 → ℝ := fun t i => counterexamplePopulation t i
  have hgraph : ∀ j, (counterexampleNeighbors j).card = 3 ∧ j ∉ counterexampleNeighbors j := by
    decide
  have hsymm : ∀ i j, i ∈ counterexampleNeighbors j ↔ j ∈ counterexampleNeighbors i := by
    decide
  have hpos : 0 < counterexampleBeta 0 := by
    apply Real.log_pos
    norm_num [counterexampleBase]
  have hmass : ∀ t ≤ 1, (∀ i, 0 ≤ p t i) ∧ ∑ i, p t i = 1 := by
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · refine ⟨fun i => ?_, ?_⟩
      · change 0 ≤ (counterexamplePopulation 0 i : ℝ)
        exact_mod_cast counterexample_initial_nonneg i
      · change (∑ i, (counterexamplePopulation 0 i : ℝ)) = 1
        exact_mod_cast counterexample_initial_mass
    · refine ⟨fun i => ?_, ?_⟩
      · change 0 ≤ (counterexamplePopulation 1 i : ℝ)
        exact_mod_cast counterexample_updated_nonneg i
      · change (∑ i, (counterexamplePopulation 1 i : ℝ)) = 1
        exact_mod_cast counterexample_updated_mass
  have hstart : p 0 = annealingGibbs counterexampleEnergy (counterexampleBeta 0) := by
    funext i
    symm
    exact counterexample_gibbs_cast _ (counterexample_base_pos 0) i
  have hstep : ∀ t < 1, ∀ i, p (t + 1) i =
      ∑ j, glauberTransition counterexampleNeighbors 3 counterexampleEnergy
        (counterexampleBeta (t + 1)) i j * p t j := by
    intro t ht i
    have hz : t = 0 := by omega
    subst t
    change (counterexamplePopulation 1 i : ℝ) =
      ∑ j, glauberTransition counterexampleNeighbors 3 counterexampleEnergy
        (Real.log (counterexampleBase 1 : ℝ)) i j * (counterexamplePopulation 0 j : ℝ)
    simp only [counterexample_transition_cast _ (counterexample_base_pos 1),
      counterexamplePopulation, Nat.one_ne_zero, ite_false, ite_true, Rat.cast_sum, Rat.cast_mul]
  have hbound := h 8 3 1 counterexampleNeighbors counterexampleEnergy counterexampleBeta p
    (by decide) (by decide) hgraph hsymm hpos counterexample_beta_rises hmass hstart hstep 1 (by decide)
  have hcast : annealingActivity counterexampleNeighbors 3 counterexampleEnergy (counterexampleBeta 2)
      (p 1) = (counterexampleActivity : ℝ) := by
    unfold annealingActivity counterexampleActivity counterexampleBeta
    simp only [p, counterexample_transition_cast _ (counterexample_base_pos 2),
      Rat.cast_sum, Rat.cast_mul]
  change annealingActivity _ _ _ (counterexampleBeta 2) (p 1) ≤ _ at hbound
  rw [hcast] at hbound
  have hgt : (1 / 2 : ℝ) < (counterexampleActivity : ℝ) := by
    have hgt' : ((1 / 2 : ℚ) : ℝ) < (counterexampleActivity : ℝ) :=
      Rat.cast_lt.mpr counterexample_activity_exceeds_half
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hgt'
  exact (not_lt_of_ge hbound) hgt
