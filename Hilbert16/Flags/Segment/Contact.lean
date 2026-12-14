module

public import Hilbert16.Flags.Segment.Master
public import Hilbert16.Flags.ActiveSite

@[expose] public section

/-! Reaching the active region only requires a fixed factor
of two in the discarded contour widths. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

variable {δ : ℝ}
omit [Fintype ι] in
lemma Origin.active (h : T.Origin i P) (he : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in T.points 0 (T.active i δ),P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B U i δ := by
  have hu := T.active_zone i δ 0
  filter_upwards [h.zone.filter_mono hu,h.filter_mono hu,T.here 0 (T.active i δ)] with x hz hx ht
  refine ⟨hz,fun j hj hv => ht.1.2 j hj (((T.D x.1).core_iff he).mpr ?_)⟩
  rw [hx.1,hx.2.1,hx.2.2] at hv
  exact hv

variable [l.NeBot] (h : T.MasterTrial y bg i g)
    (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h hc hA hp

theorem MasterTrial.reaches_active :
    ∃ (X : L.TargetFamily ℛ B (Y:=ι→ℂ)) (d : ℕ) (R : β × ℂ → Gaussian.Request ι d) (C : ℝ),
      X.TargetJets bg R ∧ Gaussian.Request.Receding R y C ℛ ∧ X.point =ᶠ[ℛ] g ∧ X.place =ᶠ[ℛ] Prod.snd ∧
      ∀ δ ∈ Ioc (0:ℝ) 1,T.points 0 (T.active i δ) ≤ X.part A (U+1) i (2*δ) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨d,R,C,hd,hR,hr⟩,⟨k,hk,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  refine ⟨X,d,R,C,hR,hr,hx,?_,fun δ he => ?_⟩
  · rw [hh.place]
    exact hP.mono fun _ h => h.2.2
  have ht := T.active_zone i δ 0
  have hv : Tendsto id (T.points 0 (T.active i δ)) ℛ := tendsto_id.mono_left ht
  exact le_inf ht (le_principal_iff.mpr ((hh.reindex hv).active (S.reindex hv)
    (by linarith [hc.fixed.large]) hp (lt_add_one U) hk he.1.le (by linarith [he.1]) (hP.active he)))

theorem MasterTrial.freezes {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
    (hf : L.RowFreezes bg y A i F S) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∃ r > 0,∃ C,∀ᶠ x in T.points 0 (T.active i δ),
      L.FrozenAt bg i F S N r (jetPrice i (g x) x.2 C) (g x) := by
  have he : Tendsto (fun x : ℝ => 2*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < 2*x
    exact mul_pos two_pos hx
  obtain ⟨X,_,_,_,hq,hr,hx,ht,hu⟩ := h.reaches_active hc hA hp
  filter_upwards [TestPath.small_parameters one_pos,he.eventually (hf X hq hr (hp.trans (lt_add_one U).le))] with δ hδ hf N
  obtain ⟨r,hr,C,hC⟩ := hf N
  refine ⟨r,hr,C,?_⟩
  have hs := T.active_zone i δ 0
  filter_upwards [hC.filter_mono (hu δ hδ),hx.filter_mono hs,ht.filter_mono hs] with x he hx ht
  rwa [hx,ht] at he

end Hilbert16.Flags.Layout.Moving
