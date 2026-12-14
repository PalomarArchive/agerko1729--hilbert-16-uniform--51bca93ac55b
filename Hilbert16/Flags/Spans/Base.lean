module

public import Hilbert16.Flags.PrimaryProbe
public import Hilbert16.Flags.WideTaylor

@[expose] public section

/-! Isolation at the lowest rate bounds the difference from a moving analytic pilot. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

variable {T} [m.NeBot]

lemma Regular.damp_base (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ v > 0,Tendsto (weight (T.Z 0) v * G) (T.points (k+1) (T.core 0 δ)) (𝓝 0) := by
  obtain ⟨η,he,hs,r,hr,K,hK⟩ := ((TestPath.small_parameters hd.1).and
    ((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and hc)).exists
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans hd.2⟩
  let H := weight (T.Z 0) (r/2)
  have ha : T.Regular 0 k (T.zone 0) H := by
    refine .of_hol (.of_forall fun x => ?_) ((T.weight_growth k 0 (r/2)).restrict (T.sectors k 0))
    exact (analyticAt_const.mul (T.primary_hol x)).cexp
  have hb : Decays (T.points k (T.collar 0 η)) (T.V 0) (H*G) := by
    refine ⟨r/2,half_pos hr,K,?_⟩
    filter_upwards [hK,T.collar_size 0 k η] with x hx hv
    have hu : (T.Z 0 x).re ≤ T.V 0 x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [hs.2]))
    rw [Pi.mul_apply,norm_mul,show ‖H x‖ = Real.exp (r/2*(T.Z 0 x).re) from norm_weight ..]
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hu hr.le]
  have hh (σ : ℝ) : Tendsto (H*G) (T.half k (T.edge 0 η) 0 σ) (𝓝 0) :=
    (hb.tendsto (T.v_large 0 k _)).mono_left (inf_le_left.trans (T.edge_collar _ _ hη))
  have hu := ((ha.mul h).restrict (T.core_zone _ _ hη)).estimate.limit hη (hh 1) (hh (-1))
  exact ⟨r/2,half_pos hr,hu.2.mono_left (cores_le hη hd he.2)⟩

lemma Regular.base_extension (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (ht : T.ThinDefect k (T.zone 0) G) :
    ∃ v > 0,T.CenterExtension 0 (k+1) v 0 G G := by
  obtain ⟨v,hv,hc⟩ := h.damp_base hc ⟨one_pos,le_rfl⟩
  exact ⟨v,hv,h.restrict (T.later (Nat.le_succ _)),ht.restrict (T.later (Nat.le_succ _)),hc,.of_forall fun _ => .rfl⟩

lemma Regular.base_trace (h : T.Regular 0 k (T.zone 0) G)
    (hc : ∀ᶠ η in 𝓝[>] 0,Decays (T.points k (T.collar 0 η)) (T.V 0) G) (ht : T.ThinDefect k (T.zone 0) G)
    (hf : Decays (T.flank 0 k) (T.re 0) G) (N : ℕ) (he : 0 < ε) :
    ∀ᶠ x in T.points (k+2) (T.zone 0),Traced G N ε x := by
  have hd : ∀ᶠ x in T.points (k+1) (T.zone 0),(T.divisionCost 0 x)^N * ‖G x‖ ≤ ε/2 := by
    refine T.flank_join (division_decay (T.flank_le _ _) (decay_flank_later hf (by omega)) N (half_pos he)) (fun δ hδ => ?_)
    obtain ⟨v,hv,hn⟩ := h.damp_base hc hδ
    refine division_decay (T.core_zone _ _ hδ) ⟨v,hv,0,?_⟩ N (half_pos he)
    filter_upwards [hn.norm.eventually_le_const (by simp : ‖(0:ℂ)‖<1)] with x hx
    rw [zero_sub,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    simpa only [Pi.mul_apply,norm_mul,norm_weight,re] using hx
  obtain ⟨v,hv,hF⟩ := h.base_extension hc ht
  filter_upwards [hF.exterior hv N he,hd.filter_mono (T.later (Nat.le_succ _))] with x hF hd
  exact hF hd (by rw [sub_self,norm_zero];positivity)

end Hilbert16.Flags.Layout.Moving
