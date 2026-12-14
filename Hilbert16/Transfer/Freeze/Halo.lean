module

public import Hilbert16.Flags.Freezing.Tests
public import Hilbert16.Transfer.Gevrey.Freeze

@[expose] public section

/-! Perturbations on complex balls in the ambient coordinates of an
active row. Their radii are exponentially small at the current scale. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  [NormedAddCommGroup Y] (ord : β × ℂ → Y) (i : Fin (n+1)) (e : ℝ)

abbrev Ambient (β Y : Type) (n : ℕ) := (β × ℂ) × Point n Y

def halo : Filter (Ambient β Y n) :=
  comap Prod.fst (T.points 0 (T.active i e)) ⊓
    𝓟 {v | v.2 ∈ closedBall (lowerPoint i (T.point ord v.1)) (Real.exp (-T.re i v.1))}

lemma halo_iff {P : Ambient β Y n → Prop} :
    (∀ᶠ v in T.halo ord i e, P v) ↔ ∀ᶠ x in T.points 0 (T.active i e),
      ∀ w ∈ closedBall (lowerPoint i (T.point ord x)) (Real.exp (-T.re i x)), P (x,w) := by
  rw [halo,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun x hx w hw => hx (x,w) rfl hw
  exact fun h => h.mono fun _ hx v hv hw => by subst_vars; exact hx v.2 hw

lemma halo_proj : Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.active i e)) :=
  tendsto_comap.mono_left inf_le_left
lemma halo_zone : Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.zone i)) :=
  (T.halo_proj ord i e).mono_right (T.active_zone i e 0)
lemma halo_annulus (he : e ∈ Ioc (0:ℝ) 1) :
    Tendsto Prod.fst (T.halo ord i e) (T.points 0 (T.annulus i)) :=
  (T.halo_proj ord i e).mono_right (T.active_annulus i 0 he)

lemma halo_mem : ∀ᶠ v in T.halo ord i e,
    dist v.2 (lowerPoint i (T.point ord v.1)) ≤ Real.exp (-T.re i v.1) :=
  eventually_mem_principal _ |>.filter_mono inf_le_right

lemma halo_large : Tendsto (fun v => T.re i v.1) (T.halo ord i e) atTop :=
  (T.re_large i 0).comp (T.halo_zone ord i e)

lemma halo_small : Tendsto (fun v => Real.exp (-T.re i v.1)) (T.halo ord i e) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (T.halo_large ord i e))

lemma halo_ord : ∀ᶠ v in T.halo ord i e, dist v.2.2 (ord v.1) ≤ Real.exp (-T.re i v.1) := by
  filter_upwards [T.halo_mem ord i e] with v hv
  exact (le_max_right _ _).trans hv

lemma halo_coord {j : Fin (n+1)} (hj : j ≤ i) :
    ∀ᶠ v in T.halo ord i e, dist (v.2.1 j) (T.Z j v.1) ≤ Real.exp (-T.re i v.1) := by
  filter_upwards [T.halo_mem ord i e] with v hv
  have h := (dist_le_pi_dist v.2.1 (lowerPoint i (T.point ord v.1)).1 j).trans ((le_max_left _ _).trans hv)
  simpa only [lowerPoint,point,ite_eq_left hj] using h

lemma ord_gap : Tendsto (fun v => v.2.2 - ord v.1) (T.halo ord i e) (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [dist_eq_norm] using T.halo_ord ord i e) (T.halo_small ord i e)

lemma coord_gap {j : Fin (n+1)} (hj : j ≤ i) :
    Tendsto (fun v => v.2.1 j - T.Z j v.1) (T.halo ord i e) (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [dist_eq_norm] using T.halo_coord ord i e hj) (T.halo_small ord i e)

variable {T ord} [m.NeBot] [NormedSpace ℂ Y] {J K : Set Y}

lemma OnBand.halo_compact (ho : T.OnBand ord K 0) {P : Ambient β Y n → Prop}
    (h : ∀ u ≤ T.halo ord i e, ∀ y ∈ K, Tendsto (ord ∘ Prod.fst) u (𝓝 y) →
      Tendsto (fun v => v.2.2) u (𝓝 y) → ∀ᶠ v in u, P v) : ∀ᶠ v in T.halo ord i e, P v := by
  refine Generated.eventually_compact ho.compact ((T.halo_zone ord i e).eventually (ho.higher (Fin.zero_le i)).mem)
    fun u hu y hy ht => h u hu y hy ht ?_
  simpa only [zero_add,sub_add_cancel] using ((T.ord_gap ord i e).mono_left hu).add ht

lemma OnBand.halo_open (ho : T.OnBand ord K 0) (hj : IsOpen J) (hk : K ⊆ J) :
    ∀ᶠ v in T.halo ord i e, v.2.2 ∈ J :=
  ho.halo_compact i e fun _ _ _ hy _ ht => ht.eventually (hj.mem_nhds (hk hy))

end Hilbert16.Flags.Layout.Moving
