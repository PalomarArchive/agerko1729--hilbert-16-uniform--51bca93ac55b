module

public import Hilbert16.Flags.JetLossGraph
public import Hilbert16.Flags.JetLossProduct
public import Hilbert16.Implicit.Wirtinger

@[expose] public section

/-! A nonsingular limiting Jacobian controls all finite
orders of a family of exact implicit solutions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit
variable {α X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {s : α → X → E} {K : α → X × E → E} {N : ℕ}

structure JetRoot (l : Filter α) (V : α → ℝ) (N : ℕ) (K : α → X × E → E)
    (s : α → X → E) (x : α → X) : Prop where
  late : Tendsto V l atTop
  equation : ∀ᶠ a in l,∀ᶠ z in 𝓝 (x a),K a (z,s a z) = 0
  smooth : ∀ᶠ a in l,ContDiffAt ℝ (N+1:ℕ) (s a) (x a)
  field : ExpJets l V (N+1) K (fun a => (x a,s a (x a)))
  value : ExpBound l V (fun a => s a (x a))
  slope : ∃ d : (E →L[ℝ] E)ˣ,Tendsto (fun a => ds (K a) (x a,s a (x a))) l (𝓝 (d:E →L[ℝ] E))

namespace JetRoot
variable (h : JetRoot l V N K s x)
local notation "p" => fun a => (x a,s a (x a))
include h

lemma near : ∀ᶠ a in l,∀ᶠ z in 𝓝 (x a),RegularAt (K a) (s a) z := by
  obtain ⟨d,hd⟩ := h.slope
  have he := hd.eventually (Units.isOpen.eventually_mem d.isUnit)
  have hn : ((N+1:ℕ):WithTop ℕ∞) ≠ 0 := by simp
  filter_upwards [he,h.field.regular,h.smooth,h.equation] with a he hk hs hz
  have hh : ContinuousAt (Implicit.graph (s a)) (x a) := continuousAt_id.prodMk hs.continuousAt
  have hd : ContinuousAt (ds (K a)) ((p) a) := (hk.continuousAt_fderiv hn).clm_comp continuousAt_const
  filter_upwards [hs.eventually (by simp),hh.eventually (hk.eventually (by simp)),
    hh.eventually (hd.eventually (Units.isOpen.eventually_mem he)),eventually_eventually_nhds.mpr hz] with z hs hk hd hz
  exact ⟨hz,hs.differentiableAt hn,hk.differentiableAt hn,hd⟩

omit [CompleteSpace E] in
lemma dp_bound : ExpJets l V N (fun a => dp (K a)) p := by
  let D := (ContinuousLinearMap.compL ℝ X (X × E) E).flip (ContinuousLinearMap.inl ℝ X E)
  exact (h.field.diff h.late).linear h.late D

omit [CompleteSpace E] in
lemma ds_bound : ExpJets l V N (fun a => ds (K a)) p := by
  let D := (ContinuousLinearMap.compL ℝ E (X × E) E).flip (ContinuousLinearMap.inr ℝ X E)
  exact (h.field.diff h.late).linear h.late D

lemma inverse_bound : ExpJets l V N (fun a => Ring.inverse ∘ ds (K a)) p := by
  obtain ⟨d,hd⟩ := h.slope
  have hi := (analyticAt_inverse (𝕜:=ℝ) d).contDiffAt (n:=N)
  exact (ExpJets.at_limit h.late hd hi).comp (f:=fun a => ds (K a)) h.ds_bound h.late

lemma velocity_bound : ExpJets l V N (fun a z => -(Ring.inverse (ds (K a) z)).comp (dp (K a) z)) p := by
  have hu := h.inverse_bound.bilin h.dp_bound h.late (ContinuousLinearMap.compL ℝ X E E)
  exact hu.linear h.late (-ContinuousLinearMap.id ℝ (X →L[ℝ] E))

theorem bound : ExpJets l V (N+1) s x := by
  have hr (k : ℕ) (hk : k ≤ N+1) : ∀ᶠ a in l,ContDiffAt ℝ k (s a) (x a) :=
    h.smooth.mono fun _ h => h.of_le (by exact_mod_cast hk)
  have hu : ∀ k : ℕ,k ≤ N+1 → ExpJets l V k s x := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨hr 0 hk,fun t ht => ?_⟩
      obtain rfl : t=0 := by omega
      exact h.value.of_le (.of_forall fun _ => (norm_iteratedFDeriv_zero ..).le)
    | succ k ih =>
      intro hk
      have hi := (h.velocity_bound.lower (show k ≤ N by omega)).graph (ih (by omega)) h.late
      have hd : ExpJets l V k (fun a => fderiv ℝ (s a)) x :=
        hi.congr (h.near.mono fun _ h => h.mono fun _ h => h.derivative.fderiv.symm)
      exact ExpJets.next h.value hd (hr _ hk)
  exact hu _ le_rfl

end JetRoot
end Hilbert16.Flags


