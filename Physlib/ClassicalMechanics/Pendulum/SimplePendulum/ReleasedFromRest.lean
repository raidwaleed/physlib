/-
Copyright (c) 2026 Rithwik Ranganathan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rithwik Ranganathan
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle
/-!

# The simple pendulum released from rest

## i. Overview

This module collects what is known about the simple pendulum released from rest at an angle
`θ₀`, across both the exact nonlinear dynamics and the small-angle approximation.

For the exact equation of motion, this module begins the identification of
`SimplePendulum.periodFormula` with the actual period of the nonlinear pendulum, the theorem
left open by `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`. The classical
argument (Landau & Lifshitz, §11, Problem 1) starts from the energy first integral: multiplying
the equation of motion by the angular velocity and integrating once, using energy conservation,
gives `θ̇² = (2g/ℓ)(cos θ - cos θ₀)` along a solution released from rest at the angle `θ₀`. That
identity follows from energy conservation and the initial data. When `|θ₀| < π`, it combines
with continuity to show that `|θ| ≤ |θ₀|` at all times, with equality exactly when the angular
velocity vanishes. For `0 < θ₀ < π`, any smooth solution defined for all time reaches the
bottom in finite time with a strictly decreasing angle along the descent. See the module
docstring of `PeriodFormula` for the remaining milestones.

For the small-angle approximation, this module also records the linearized motion released from
rest, the cosine `θ₀ cos (ω t)`: its identification with the small-angle trajectory of the
corresponding initial data, its initial angle and vanishing initial angular velocity, and its
dynamics — satisfying the linearized equation of motion and being periodic with the small-angle
period.

## ii. Key results

- `SimplePendulum.inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero`: along a solution `θ` of
  the exact equation of motion with `θ 0 0 = θ₀` and released from rest,
  `I θ̇² = 2 m g ℓ (cos θ - cos θ₀)` at every instant.
- `SimplePendulum.sq_deriv_eq_of_isSolution_of_deriv_zero`: the same identity with the mass and
  moment of inertia cancelled, `θ̇² = 2 ω² (cos θ - cos θ₀)`.
- `SimplePendulum.sq_deriv_eq_of_isSolution_of_deriv_zero'`: the classical form,
  `θ̇² = (2 g / ℓ) (cos θ - cos θ₀)`.
- `SimplePendulum.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero` bounds the absolute angle
  by its initial value when `|θ₀| < π`.
- `SimplePendulum.deriv_eq_zero_iff_abs_angle_eq_abs_initial` characterizes zero angular velocity
  by equality in that bound.
- `SimplePendulum.exists_first_zero_of_isSolution_of_deriv_zero` gives the first bottom crossing
  for `0 < θ₀ < π`, together with strict descent and negative angular velocity until the crossing.
- `SimplePendulum.releasedFromRest` is the small-angle motion released from rest at angle `θ₀`,
  the cosine `θ₀ cos (ω t)`, identified with the small-angle trajectory of the corresponding
  initial data by `releasedFromRest_eq`, with its initial data recorded by
  `releasedFromRest_at_zero` and `releasedFromRest_velocity_at_zero`, and its dynamics by
  `releasedFromRest_linearizedEquationOfMotion` and `releasedFromRest_periodic`.

## iii. Table of contents

- A. The nonlinear motion released from rest
  - A.1. The energy first integral
  - A.2. Amplitude bound and turning points
  - A.3. First descent
- B. The linearized motion released from rest
  - B.1. The motion and its identification with the small-angle trajectory
  - B.2. Initial data and dynamics

## iv. References

- Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1 (the quadrature of the energy first
  integral on the descent).
- The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the theorem
  this quadrature is a first step towards.
- The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.SmallAngle`, for the small-angle
  approximation and its solution theory, of which section B is a specialization.

-/

@[expose] public section

namespace ClassicalMechanics
open Real InnerProductSpace Time
open scoped ContDiff

namespace SimplePendulum

variable (S : SimplePendulum)

/-!

## A. The nonlinear motion released from rest

-/

/-!

### A.1. The energy first integral

A solution released from rest at the angle `θ₀` has, at the initial instant, vanishing kinetic
energy and potential energy `m g ℓ (1 - cos θ₀)`; by energy conservation this total is carried
unchanged to every later instant, and reading off the kinetic energy there gives the quadrature.
The computation is the same rearrangement used throughout `SimplePendulum.Basic`, so no new
analytic input is needed here, only the two special values of the energy at time `0`.

-/

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral holds at every instant in the form
  `I θ̇² = 2 m g ℓ (cos θ - cos θ₀)`, with the moment of inertia `I` and the mass `m` not yet
  cancelled. This is read off from energy conservation (`IsSolution.energy_eq`) at the two
  special values of the energy at time `0`: zero kinetic energy and potential energy
  `m g ℓ (1 - cos θ₀)`. -/
lemma inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    S.inertia * (∂ₜ θ t 0) ^ 2 = 2 * (S.m * S.g * S.ℓ) * (Real.cos (θ t 0) - Real.cos θ₀) := by
  have hE := h.energy_eq t
  simp only [energy_eq, kineticEnergy_eq, potentialEnergy_eq, hv0, hx0, inner_zero_left,
    mul_zero, zero_add] at hE
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at hE
  linear_combination 2 * hE

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral holds with the mass cancelled,
  `θ̇² = 2 ω² (cos θ - cos θ₀)`, where `ω = √(g/ℓ)`. -/
lemma sq_deriv_eq_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    (∂ₜ θ t 0) ^ 2 = 2 * S.ω ^ 2 * (Real.cos (θ t 0) - Real.cos θ₀) := by
  have hkey := S.inertia_mul_sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t
  have h' : S.inertia * ((∂ₜ θ t 0) ^ 2 - 2 * S.ω ^ 2 * (Real.cos (θ t 0) - Real.cos θ₀)) = 0 := by
    linear_combination hkey - 2 * (Real.cos (θ t 0) - Real.cos θ₀) * S.ω_sq_mul_inertia
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left S.inertia_ne_zero)

/-- Along a solution of the simple pendulum with `θ 0 0 = θ₀` and released from rest,
  `∂ₜ θ 0 = 0`, the energy first integral in the classical `g / ℓ` form:
  `θ̇² = (2 g / ℓ) (cos θ - cos θ₀)`. -/
lemma sq_deriv_eq_of_isSolution_of_deriv_zero'
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    (∂ₜ θ t 0) ^ 2 = 2 * (S.g / S.ℓ) * (Real.cos (θ t 0) - Real.cos θ₀) := by
  rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t, S.ω_sq]

/-!

### A.2. Amplitude bound and turning points

Below the inverted position, the initial energy is smaller than the potential energy at either
angle `±π`. By continuity the angle stays in `(-π, π)`. On this interval the cosine decreases
as the absolute angle increases, so the first integral bounds the absolute angle by its initial
value and determines when the angular velocity vanishes.

-/

/-- A nonlinear pendulum released from rest at an absolute angle less than `π` stays within
  its initial amplitude. -/
lemma abs_angle_le_abs_initial_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) (t : Time) : |θ t 0| ≤ |θ₀| := by
  have hω : 0 < 2 * S.ω ^ 2 := mul_pos (by norm_num) (pow_pos S.ω_pos 2)
  have hcos (u : Time) : cos θ₀ ≤ cos (θ u 0) := by
    have hsq := sq_nonneg (∂ₜ θ u 0)
    rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 u] at hsq
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsq hω)
  have hcos₀ : -1 < cos θ₀ := by
    simpa only [Real.cos_pi, Real.cos_abs] using
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ₀) le_rfl hθ₀
  have hcont : Continuous (fun u : Time => |θ u 0|) :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp h.contDiff.continuous).abs
  have hangle : |θ t 0| < π := by
    by_contra! ht
    have hmem : π ∈ Set.Icc (|θ 0 0|) (|θ t 0|) :=
      ⟨by simpa only [hx0] using hθ₀.le, ht⟩
    obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hcont hmem
    change |θ u 0| = π at hu
    have hle : cos θ₀ ≤ cos |θ u 0| := by
      simpa only [Real.cos_abs] using hcos u
    rw [hu, Real.cos_pi] at hle
    exact hcos₀.not_ge hle
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨abs_nonneg θ₀, hθ₀.le⟩ ⟨abs_nonneg _, hangle.le⟩).mp
  simpa only [Real.cos_abs] using hcos t

/-- For a nonlinear pendulum released from rest at an absolute angle less than `π`, the angular
  velocity vanishes exactly when the absolute angle equals its initial value. -/
lemma deriv_eq_zero_iff_abs_angle_eq_abs_initial
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ) (hx0 : θ 0 0 = θ₀)
    (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π) (t : Time) :
    ∂ₜ θ t 0 = 0 ↔ |θ t 0| = |θ₀| := by
  have hbound := S.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀ t
  have hmem : |θ t 0| ∈ Set.Icc 0 π := ⟨abs_nonneg _, hbound.trans hθ₀.le⟩
  have hω : 2 * S.ω ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ S.ω_ne_zero)
  calc
    ∂ₜ θ t 0 = 0 ↔ (∂ₜ θ t 0) ^ 2 = 0 := sq_eq_zero_iff.symm
    _ ↔ cos (θ t 0) = cos θ₀ := by
      rw [S.sq_deriv_eq_of_isSolution_of_deriv_zero h hx0 hv0 t, mul_eq_zero,
        or_iff_right hω, sub_eq_zero]
    _ ↔ |θ t 0| = |θ₀| := by
      rw [← Real.cos_abs (x := θ t 0), ← Real.cos_abs (x := θ₀)]
      exact ⟨Real.strictAntiOn_cos.injOn hmem ⟨abs_nonneg _, hθ₀.le⟩, congrArg Real.cos⟩

/-!

### A.3. First descent

While the angle is positive, the amplitude bound keeps it below `π` and the equation of
motion gives strictly negative angular acceleration. If the angle stayed positive forever,
the angular velocity would stay below a fixed negative value after any positive time.
The mean value theorem would then contradict positivity in finite time.

-/

section FirstDescent

open Set

private lemma angle_hasDerivAt_of_isSolution
    {θ : Time → EuclideanSpace ℝ (Fin 1)} (h : S.IsSolution θ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => θ (toRealCLE.symm s) 0) (∂ₜ θ (toRealCLE.symm t) 0) t := by
  have hθ := hasDerivAt_comp_toRealCLE_symm θ t (h.contDiff.differentiable (by simp) _)
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t hθ

private lemma angularVelocity_hasDerivAt_of_isSolution
    {θ : Time → EuclideanSpace ℝ (Fin 1)} (h : S.IsSolution θ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∂ₜ θ (toRealCLE.symm s) 0)
      (-(S.ω ^ 2 * Real.sin (θ (toRealCLE.symm t) 0))) t := by
  have hacc := eq_neg_of_add_eq_zero_left
    ((S.equationOfMotion_iff_scalar θ).mp h.equationOfMotion (toRealCLE.symm t))
  rw [← hacc]
  have hv := hasDerivAt_comp_toRealCLE_symm (∂ₜ θ) t
    (deriv_differentiable_of_contDiff θ h.contDiff _)
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t hv

private lemma angularVelocity_strictAntiOn_of_pos_angle
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ b : ℝ} (h : S.IsSolution θ)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (hθ₀ : |θ₀| < π)
    (hpos : ∀ t ∈ Ioo 0 b, 0 < θ (toRealCLE.symm t) 0) :
    StrictAntiOn (fun t : ℝ => ∂ₜ θ (toRealCLE.symm t) 0) (Icc 0 b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 b)
    (fun t _ => (S.angularVelocity_hasDerivAt_of_isSolution h t).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(S.angularVelocity_hasDerivAt_of_isSolution h t).deriv]
  have hbound := S.abs_angle_le_abs_initial_of_isSolution_of_deriv_zero h hx0 hv0 hθ₀
    (toRealCLE.symm t)
  have hlt := (le_abs_self (θ (toRealCLE.symm t) 0)).trans_lt (hbound.trans_lt hθ₀)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (hpos t ht) hlt
  exact neg_lt_zero.mpr (mul_pos (pow_pos S.ω_pos 2) hsin)

private lemma exists_zero_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (h₀ : 0 < θ₀) (hπ : θ₀ < π) :
    ∃ t : ℝ, 0 ≤ t ∧ θ (toRealCLE.symm t) 0 = 0 := by
  let f (t : ℝ) := θ (toRealCLE.symm t) 0
  let v (t : ℝ) := ∂ₜ θ (toRealCLE.symm t) 0
  have hd (t : ℝ) : HasDerivAt f (v t) t := S.angle_hasDerivAt_of_isSolution h t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hf0 : 0 < f 0 := by simpa only [f, map_zero, hx0] using h₀
  have hvzero : v 0 = 0 := by simp [v, hv0]
  have hθabs : |θ₀| < π := by rwa [abs_of_pos h₀]
  by_contra hz
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < f t := by
    by_contra! ht'
    obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc' ht hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨ht', hf0.le⟩)
    exact hz ⟨s, hs.1, hEq⟩
  have hvmono (b : ℝ) : StrictAntiOn v (Icc 0 b) :=
    S.angularVelocity_strictAntiOn_of_pos_angle h hx0 hv0 hθabs
      (fun t ht => hpos t ht.1.le)
  have hv1 : v 1 < 0 := by
    simpa only [hvzero] using hvmono 1
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) (zero_lt_one : (0 : ℝ) < 1)
  -- The mean value theorem bounds the angle by the line with slope v 1 from time 1.
  let T : ℝ := 1 + f 1 / (-v 1)
  have hT : 1 < T := lt_add_of_pos_right _ (div_pos (hpos 1 zero_le_one) (neg_pos.mpr hv1))
  obtain ⟨s, hs, hsec⟩ := exists_hasDerivAt_eq_slope f v hT hc.continuousOn (fun t _ => hd t)
  have hvel : v s ≤ v 1 :=
    (hvmono T).antitoneOn ⟨zero_le_one, hT.le⟩ ⟨zero_le_one.trans hs.1.le, hs.2.le⟩ hs.1.le
  rw [hsec] at hvel
  have hle := (div_le_iff₀ (sub_pos.mpr hT)).mp hvel
  have hspan : T - 1 = f 1 / (-v 1) := by dsimp only [T]; ring
  have hprod : v 1 * (T - 1) = -f 1 := by
    calc
      _ = -((T - 1) * (-v 1)) := by ring
      _ = -f 1 := by rw [hspan, div_mul_cancel₀ _ (neg_pos.mpr hv1).ne']
  linarith [hpos T (zero_le_one.trans hT.le)]

/-- Any smooth solution defined for all time and released from rest with `0 < θ₀ < π` reaches
the bottom at a first positive time. The angle strictly decreases from release to that time,
and the angular velocity is negative after release up to and including the crossing. -/
lemma exists_first_zero_of_isSolution_of_deriv_zero
    {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ} (h : S.IsSolution θ)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (h₀ : 0 < θ₀) (hπ : θ₀ < π) :
    ∃ T : ℝ, 0 < T ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ θ (toRealCLE.symm t) 0 = 0} T ∧
      StrictAntiOn (fun t : ℝ => θ (toRealCLE.symm t) 0) (Icc 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∂ₜ θ (toRealCLE.symm t) 0 < 0 := by
  let f (t : ℝ) := θ (toRealCLE.symm t) 0
  let v (t : ℝ) := ∂ₜ θ (toRealCLE.symm t) 0
  let Z : Set ℝ := {t | 0 ≤ t ∧ f t = 0}
  have hd (t : ℝ) : HasDerivAt f (v t) t := S.angle_hasDerivAt_of_isSolution h t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hf0 : 0 < f 0 := by simpa only [f, map_zero, hx0] using h₀
  have hvzero : v 0 = 0 := by simp [v, hv0]
  have hZ : IsClosed Z := isClosed_Ici.inter (isClosed_eq hc continuous_const)
  have hZn : Z.Nonempty := S.exists_zero_of_isSolution_of_deriv_zero h hx0 hv0 h₀ hπ
  -- The nonnegative zero set is closed, so its infimum is a zero.
  let T := sInf Z
  have hleast : IsLeast Z T := hZ.isLeast_csInf hZn ⟨0, fun _ ht => ht.1⟩
  have hz : f T = 0 := hleast.1.2
  have hT : 0 < T := lt_of_le_of_ne hleast.1.1 (by
    intro heq
    exact hf0.ne' (heq.symm ▸ hz))
  have hpos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < f t := by
    by_contra! hn
    obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc' ht.1.le hc.continuousOn
      (show (0 : ℝ) ∈ Icc (f t) (f 0) from ⟨hn, hf0.le⟩)
    exact (not_le_of_gt (hs.2.trans_lt ht.2)) (hleast.2 (show s ∈ Z from ⟨hs.1, hEq⟩))
  have hθabs : |θ₀| < π := by rwa [abs_of_pos h₀]
  have hvmono : StrictAntiOn v (Icc 0 T) :=
    S.angularVelocity_strictAntiOn_of_pos_angle h hx0 hv0 hθabs hpos
  have hvneg (t : ℝ) (ht : t ∈ Ioc 0 T) : v t < 0 := by
    simpa only [hvzero] using hvmono ⟨le_rfl, hT.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
  refine ⟨T, hT, hleast, ?_, hvneg⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 T) hc.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(hd t).deriv]
  exact hvneg t ⟨ht.1, ht.2.le⟩

end FirstDescent

/-!

## B. The linearized motion released from rest

The classical small-angle experiment: the pendulum is displaced to an angle `θ₀` and released
from rest. Its small-angle motion is the cosine `θ₀ cos (ω t)`, the small-angle trajectory of
the initial conditions with initial angle `θ₀` and zero initial angular velocity; it starts at
the angle `θ₀` with vanishing angular velocity, and satisfies the linearized equation of
motion.

-/

/-!

### B.1. The motion and its identification with the small-angle trajectory

-/

/-- The small-angle motion of the pendulum released from rest at initial angle `θ₀`: the
  cosine `θ₀ cos (ω t)` of angular frequency `ω`. -/
noncomputable def releasedFromRest (θ₀ : ℝ) : Time → EuclideanSpace ℝ (Fin 1) :=
  fun t => Real.cos (S.ω * t.val) • EuclideanSpace.single (0 : Fin 1) θ₀

/-- The motion released from rest at angle `θ₀` is the small-angle trajectory of the initial
  conditions with initial angle `θ₀` and zero initial angular velocity. -/
lemma releasedFromRest_eq (θ₀ : ℝ) :
    S.releasedFromRest θ₀ = S.smallAngleTrajectory ⟨EuclideanSpace.single 0 θ₀, 0⟩ := by
  funext t
  ext i
  simp [releasedFromRest, smallAngleTrajectory,
    HarmonicOscillator.InitialConditions.trajectory, toHarmonicOscillator_ω]

/-!

### B.2. Initial data and dynamics

-/

/-- At time `0` the motion released from rest at angle `θ₀` is at the angle `θ₀`. -/
@[simp]
lemma releasedFromRest_at_zero (θ₀ : ℝ) :
    S.releasedFromRest θ₀ 0 = EuclideanSpace.single 0 θ₀ := by
  simp [releasedFromRest]

/-- The motion released from rest at angle `θ₀` is genuinely released from rest: its angular
  velocity at time `0` vanishes. -/
@[simp]
lemma releasedFromRest_velocity_at_zero (θ₀ : ℝ) : ∂ₜ (S.releasedFromRest θ₀) 0 = 0 := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_velocity_at_zero ⟨EuclideanSpace.single 0 θ₀, 0⟩

/-- The motion released from rest at angle `θ₀` satisfies the linearized equation of
  motion. -/
lemma releasedFromRest_linearizedEquationOfMotion (θ₀ : ℝ) :
    S.LinearizedEquationOfMotion (S.releasedFromRest θ₀) := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_linearizedEquationOfMotion ⟨EuclideanSpace.single 0 θ₀, 0⟩

/-- The motion released from rest at angle `θ₀` is periodic with the small-angle period: after
  each time `2π √(ℓ/g)` the motion returns to the angle `θ₀` with zero angular velocity. -/
lemma releasedFromRest_periodic (θ₀ : ℝ) :
    Function.Periodic (S.releasedFromRest θ₀) (S.smallAnglePeriod : Time) := by
  rw [S.releasedFromRest_eq θ₀]
  exact S.smallAngleTrajectory_periodic ⟨EuclideanSpace.single 0 θ₀, 0⟩

end SimplePendulum

end ClassicalMechanics

end
