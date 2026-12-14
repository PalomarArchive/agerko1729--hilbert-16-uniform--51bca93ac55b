module

public import Hilbert16.Transfer.Freeze.Radius
public import Hilbert16.Flags.Freezing.Tree

@[expose] public section

/-! Holomorphic weights of partial affine charges. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {L : Layout f l n} {M : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  {F G : Point n Y → ℂ} {c : Fin (n+1) → ℝ} {g : Y → ℂ} {S : Finset (Fin (n+1))}

lemma FreezingOn.of_halo (hr : ∀ z,L.Balanced bg z → F z = G (lowerPoint i z))
    (hw : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ᶠ e in 𝓝[>] (0:ℝ),∃ C,
      ∀ᶠ v in T.halo ord i e,AnalyticAt ℂ G v.2 ∧ ‖G v.2‖ ≤ Real.exp (C*(1+T.re i v.1))) :
    L.FreezingOn M bg J i F := by
  refine ⟨.holo G,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  filter_upwards [hw T hA h] with e hw N
  obtain ⟨C,hC⟩ := hw
  apply T.Frozen_price
  exact T.freeze_hol (.of_forall fun _ w hb he => (hr w hb).trans (congrArg G he)) hC N

lemma FreezingOn.affine_weight (hM : 0 < M) (hc : ∀ j,c j ≠ 0 → j ≤ i) (hg : AnalyticOnNhd ℂ g J) (d : ℝ) :
    L.FreezingOn M bg J i (Expansion.weight (affineValue c g) d) := by
  refine FreezingOn.of_halo (G := Expansion.weight (affineValue c g) d)
    (fun z _ => congrArg (fun v => Complex.exp ((d:ℂ)*v)) (affine_lower hc z).symm) ?_
  intro β m _ A B U p T ord K hA h
  refine .of_forall fun e => ?_
  obtain ⟨D,_,hd⟩ := h.halo_affine i e (hM.trans_le hA) hc hg
  refine ⟨|d| * D,?_⟩
  filter_upwards [hd] with v hv
  refine ⟨(analyticAt_const.mul hv.1).cexp,?_⟩
  rw [Expansion.norm_weight,Real.exp_le_exp,mul_assoc]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _))

lemma FreezingOn.partial_weight (hM : 0 < M) (hc : ∀ j ∈ S,c j ≠ 0 → j ≤ i)
    (hg : AnalyticOnNhd ℂ g J) (d : ℝ) :
    L.FreezingOn M bg J i (Expansion.weight (fun z => (∑ j ∈ S,(c j:ℂ)*z.1 j)+g z.2) d) := by
  let u := fun j => if j ∈ S then c j else 0
  have hu : ∀ j,u j ≠ 0 → j ≤ i := by
    intro j hj
    by_cases h : j ∈ S
    · exact hc j h (by simpa [u,h] using hj)
    simp [u,h] at hj
  have he : affineValue u g = (fun z => (∑ j ∈ S,(c j:ℂ)*z.1 j)+g z.2) := by
    funext z
    simp only [affineValue,u,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,Finset.sum_ite_mem,
      Finset.univ_inter]
  rw [← he]
  exact FreezingOn.affine_weight hM hu hg d

end Hilbert16.Flags.Layout
