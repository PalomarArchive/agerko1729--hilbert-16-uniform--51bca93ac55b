module

public import Hilbert16.Insertion.JetTest.Ordinary

@[expose] public section

/-! Analytic limits of a lifted field from mixed derivative comparison
at the hits. No independence of the transverse input is required
for boundedness. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B D : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
variable (R : Axis.Calibrated C D)
variable {E : D.Axis} {l : Filter ℕ}

structure Compared : Prop where
  coeff : ∀ j≤m,Controlled D (divided R j)
  argument : Controlled D (argument R)
  error : D.JetZero (R.field-model R)

namespace Compared
variable {R} (h : Compared R)
include h

lemma controlled : Controlled D (model R) := by
  unfold model table; simp only [div_eq_mul_inv]
  refine Controlled.sum _ (fun j hj => ?_)
  exact ((h.coeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul (h.argument.pow j)).mul
    (Controlled.const (j.factorial:ℝ)⁻¹)

lemma smooth (ha : Smooth D R.field) : Smooth D (R.field-model R) :=
  (ha.and h.controlled.smooth).mono (fun _ hi => hi.1.sub hi.2)

theorem bound (ha : Smooth D R.field) : D.JetBound R.field := by
  have ht := (Controlled.null (h.smooth ha) h.error).add h.controlled
  rw [sub_add_cancel] at ht
  exact ht.bound

lemma subseq : ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ),StrictMono φ ∧
    ∀ j≤m,Tendsto (fun i => divided R j (D.atHit (φ i))) atTop (𝓝 (c j)) := by
  let u := fun (i : ℕ) (j : Fin (m+1)) => divided R j (D.atHit i)
  have hb (j : Fin (m+1)) : ∃ M : ℝ,∀ᶠ i in atTop,|u i j|≤M := by
    simpa only [sample_zero,Real.norm_eq_abs] using (h.coeff j (Nat.lt_succ_iff.mp j.isLt)).bound 0 0
  choose M hM using hb
  have ht : ∀ᶠ i in atTop,u i ∈ Icc (-M) M := by
    filter_upwards [eventually_all.mpr hM] with i hi
    exact ⟨fun j => (abs_le.mp (hi j)).1,fun j => (abs_le.mp (hi j)).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  let c := fun j => if h : j < m+1 then v ⟨j,h⟩ else 0
  refine ⟨φ,c,hφ,fun j hj => ?_⟩
  have hn := Nat.lt_succ_of_le hj
  simpa [c,hj,u] using (tendsto_pi_nhds.mp hv ⟨j,hn⟩)

theorem pure (hl : l≤atTop) {c : ℕ → ℝ} (ha : Smooth D R.field)
    (hi : ∀ j≤m,Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (ht : ∀ j≤m,Tendsto (divided R j ∘ D.atHit) l (𝓝 (c j))) :
    Pure E l R.field (table m c) := by
  have hp : Pure E l (model R) (table m c) := by
    unfold model table; simp only [div_eq_mul_inv]
    refine Pure.sum _ hl (fun j hj => ?_)
    have he := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hh := Pure.fixed (h.coeff j he).smooth (hi j he) hl (ht j he)
    exact (hh.mul ((hu.pure hl).pow hl j) hl).mul (Pure.const (j.factorial:ℝ)⁻¹) hl
  have he := (Pure.null (h.smooth ha) h.error hl).add hp hl
  change Pure E l (R.field-model R+model R) (0+table m c) at he
  rwa [sub_add_cancel,zero_add] at he

end Compared
end Hilbert16.Insertion.JetTest

