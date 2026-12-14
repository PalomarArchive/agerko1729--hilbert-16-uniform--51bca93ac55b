module

public import Hilbert16.Flags.IndividualProfile

@[expose] public section

/-! Advancing a family of trajectories after fixing its first
index. The remaining index and time can vary independently. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β γ ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {e : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ}
  (T : L.Moving (m ×ˢ e) A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : (β × γ) × ℂ → Point n (ι→ℂ)}
local notation "𝒰" => SProd.sprod e (atTop : Filter ℝ)


lemma growth_batch {H : γ → ℝ → ℝ} (h : ∀ x u,-B ≤ u → PointRate (H x) u)
    {v : γ × ℝ → ℝ} (hv : Tendsto v 𝒰 atTop) : Tendsto (fun x => H x.1 (v x)) 𝒰 atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [hv.eventually_ge_atTop (max (-B) (2*C-B))] with x hu
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  have ha := (h x.1 (-B) le_rfl).large
  have he := PointRate.exp_growth (h x.1) le_rfl hu
  have hh := Real.add_one_le_exp ((v x-(-B))/2)
  nlinarith [Real.exp_pos ((v x-(-B))/2)]

def fibre (a : β) : L.Moving 𝒰 A B U p drift where
  a x := T.a (a,x.1)
  b x := T.b (a,x.1)
  D x := T.D (a,x.1)
  M := T.M
  N := T.N
  common x := T.common (a,x.1)
  d x := max (T.d (a,x.1)) x.2
  start x := (T.start (a,x.1)).trans_le (le_max_left _ _)
  large i := growth_batch (fun x => (T.D (a,x)).rates i) (tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_snd)
  gaps i j hj := growth_batch (fun x => (T.D (a,x)).gaps i j hj) (tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_snd)

def focus (a : β) (g : (β × γ) × ℂ→Y) (x : (γ × ℝ) × ℂ) := g ((a,x.1.1),x.2)

lemma outer {P : β × γ→Prop} (h : ∀ᶠ x in m ×ˢ e,P x) :
    ∀ᶠ a in m,∀ᶠ t in 𝒰,P (a,t.1) := by
  obtain ⟨S,hS,R,hR,hh⟩ := mem_prod_iff.mp h
  filter_upwards [hS] with a ha
  filter_upwards [tendsto_fst.eventually hR] with t ht
  exact hh ⟨ha,ht⟩

lemma slicing {k : ℕ} {O : β × γ→Set ℂ} {P : (β × γ) × ℂ→Prop}
    (h : ∀ᶠ x in T.points k O,P x) :
    ∀ᶠ a in m,∀ᶠ x in (T.fibre a).points k (fun t => O (a,t.1)),P ((a,x.1.1),x.2) := by
  filter_upwards [outer (T.every.mp h)] with a ha
  refine (T.fibre a).every.mpr ?_
  filter_upwards [ha] with x hx z hz hv
  exact hx z hz ((add_le_add_left (le_max_left _ _) _).trans hv)

attribute [local irreducible] points TestPath.zone
lemma fibre_each {P : (β × γ) × ℂ → Prop} (h : ∀ᶠ x in T.points 0 (T.zone i),P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.fibre a).points 0 ((T.fibre a).zone i),P ((a,x.1.1),x.2) :=
  T.slicing h

lemma fibre_onward [e.NeBot] (a : β) (i : Fin (n+1)) :
    Tendsto Prod.snd ((T.fibre a).points 0 ((T.fibre a).zone i)) Deck.onward := by
  let T' := T.fibre a
  let s := T'.points 0 (T'.zone i)
  have hv : Tendsto (fun x : (γ × ℝ) × ℂ => x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_snd.comp (T'.anchor 0 (T'.zone i)))
    filter_upwards [T'.here 0 (T'.zone i)] with x hx
    exact ((le_max_right _ _).trans (T'.stage_start _ _)).trans hx.2
  have hu : Tendsto (fun x : (γ × ℝ) × ℂ => L.rate (T'.a x.1) (T'.b x.1) 0 x.2.re) s atTop := by
    refine tendsto_atTop_mono' _ ?_ ((T'.val_large 0 0 (T'.zone i)).atTop_div_const two_pos)
    filter_upwards [T'.here 0 (T'.zone i)] with x hx
    exact ((T'.D x.1).rates 0 _ ((T'.back _ _).le.trans hx.2)).lower
  refine le_inf (tendsto_comap_iff.mpr hv) (tendsto_comap_iff.mpr ?_)
  refine squeeze_zero_norm' ?_ (hu.const_div_atTop 2)
  filter_upwards [(T'.here 0 (T'.zone 0)).filter_mono (T'.zone_le (Fin.zero_le i) 0),hu.eventually_gt_atTop 0] with x hx hu
  exact (le_div_iff₀ hu).mpr ((T'.D x.1).zone_sector 0 hx.1).2.1

end Hilbert16.Flags.Layout.Moving
