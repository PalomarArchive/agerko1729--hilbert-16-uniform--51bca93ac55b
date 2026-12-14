module

public import Hilbert16.Transfer.Comparable.Certified
public import Hilbert16.Transfer.Side.Releases
public import Hilbert16.Flags.RestrictTree

@[expose] public section

/-! Estimates for comparable actions on moving sides. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

lemma side_value (hi : r ≤ i) (hk : K ⊆ J) :
    Expansion.Subexponential (L.sideFilter bg K i) (height i) P.value := by
  intro a ha
  refine side_surplus (neg_lt_zero.mpr ha) ?_
  filter_upwards [P.safe] with A hs β m _ B U p T ord H hx
  have h := hx.mono hk
  let C := ∑' w,F.B.weightOf w
  refine ⟨C,Eventually.filter_mono ((T.flank_le _ _).trans (T.zone_le hi 0)) ?_⟩
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs] with x hy hv
  exact ((P.admits.endpoint hv (h.subset hy)).2).trans
    (by simp only [zero_mul,sub_zero]; linarith [Real.add_one_le_exp C] : C ≤ Real.exp (C-0*T.re i x))

theorem side_extract (hk : K ⊆ J) {D : P.R.Keys → Tree n Y r.val}
    (hd : ∀ v x, x ∈ P.valid → P.row v x = (D v).root x)
    (e : ℝ) : ∃ s : Finset P.R.Keys,
    (P.R.spectrum P.rate).cut e ⊆ s ∧
      Expansion.Estimate (L.sideFilter bg K r) (height r) (P.value -
        ∑ v ∈ s, Expansion.weight (coord r) (-(P.R.spectrum P.rate).rate v) * (D v).root) e := by
  let d := e+1
  have he : e < d := lt_add_one _
  have hp := P.rate
  let H := 8*|d|/P.ρ
  have h₀ : 0 ≤ H := by unfold H; positivity
  have ht : H*P.ρ=8*|d| := div_mul_cancel₀ _ hp.ne'
  let S := P.R.spectrum P.rate
  refine ⟨S.cut (H*P.ρ),fun v hv => (S.mem_cut _ _).mpr (((S.mem_cut _ _).mp hv).trans ?_),?_⟩
  · rw [ht]; linarith [le_abs_self d,abs_nonneg d]
  refine side_surplus he ?_
  filter_upwards [P.safe] with A hs β m _ B U p T ord N hu
  have h := hu.mono hk
  have hle : d ≤ H*P.ρ/8 := by rw [ht]; linarith [le_abs_self d]
  obtain ⟨C,hC⟩ := (P.estimate h hs h₀).weaken ((T.re_large r 0).eventually_ge_atTop 0) hle
  refine ⟨C,Eventually.filter_mono (T.flank_le _ _) ?_⟩
  filter_upwards [hC,P.point_valid h,P.region h hs] with x h' hx hz
  have ha : T.eval ord (P.truncate H) x = (∑ v ∈ S.cut (H*P.ρ),
      Expansion.weight (T.Z r) (-(P.R.spectrum P.rate).rate v) * T.eval ord (D v).root) x := by
    change F.truncate _ _ (P.coords (T.point ord x)) = _
    rw [P.rows H _ (P.Q_ne hz),Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd _ _ hx]
    simp only [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    rfl
  simp only [Pi.sub_apply,ha,Finset.sum_apply,Pi.mul_apply] at h'
  simp only [Moving.eval,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply]
  exact h'

end Comparable
end Hilbert16.Flags.Layout



