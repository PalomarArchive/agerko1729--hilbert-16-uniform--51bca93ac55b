module

public import Hilbert16.Flags.ArcTravel
public import Hilbert16.Flags.SeedJets
public import Hilbert16.Flags.DiscJets

@[expose] public section

/-! Polynomial discs about the complex places of an arc. -/

noncomputable section
open Function Set Filter Topology Complex Metric
namespace Hilbert16.Flags
variable {β : Type} {m q : Filter β} {z : β → ℂ} {r : β → ℝ}

def surround (m : Filter β) (z : β → ℂ) (r : β → ℝ) : Filter (β × ℂ) :=
  comap Prod.fst m ⊓ 𝓟 {p | dist p.2 (z p.1) ≤ r p.1}

namespace surround
lemma every {P : β × ℂ → Prop} :
    (∀ᶠ p in surround m z r,P p) ↔ ∀ᶠ x in m,∀ w,dist w (z x) ≤ r x → P (x,w) := by
  rw [surround,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono (fun x hx t ht => hx (x,t) rfl ht)
  intro h
  filter_upwards [h] with x hx
  rintro ⟨x',t⟩ rfl ht
  exact hx t ht

lemma base : Tendsto Prod.fst (surround m z r) m := map_le_iff_le_comap.mpr inf_le_left

lemma mono_base (h : q ≤ m) : surround q z r ≤ surround m z r := inf_le_inf_right _ (comap_mono h)

lemma here : ∀ᶠ p in surround m z r,dist p.2 (z p.1) ≤ r p.1 := every.mpr (.of_forall fun _ _ h => h)

lemma drift (h : Tendsto r m (𝓝 0)) : Tendsto (fun p : β × ℂ => p.2-z p.1) (surround m z r) (𝓝 0) :=
  squeeze_zero_norm' (here.mono fun _ h => by rwa [dist_eq_norm] at h) (h.comp base)

lemma tilt (h : Tendsto r m (𝓝 0)) : Tendsto (fun p : β × ℂ => p.2.re-(z p.1).re) (surround m z r) (𝓝 0) :=
  continuous_re.continuousAt.tendsto.comp (drift h)

lemma height (h : Tendsto r m (𝓝 0)) (hz : Tendsto (im ∘ z) m (𝓝 0)) :
    Tendsto (fun p : β × ℂ => p.2.im) (surround m z r) (𝓝 0) := by
  have ht := (continuous_im.continuousAt.tendsto.comp (drift (z:=z) h)).add (hz.comp base)
  simpa only [comp_apply,sub_im,zero_im,sub_add_cancel,zero_add] using ht

lemma double (h : ∀ᶠ x in m,r x ≤ |(z x).im|) : ∀ᶠ p in surround m z r,|p.2.im| ≤ 2*|(z p.1).im| := by
  filter_upwards [here,base.eventually h] with x hx ht
  rw [dist_eq_norm] at hx
  have hu := (abs_im_le_norm (x.2-z x.1)).trans (hx.trans ht)
  rw [sub_im] at hu
  linarith only [hu,abs_sub_abs_le_abs_sub x.2.im (z x.1).im]

end surround

namespace Layout.ArcCenters
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} {P : L.ArcCenters m B y}
  {φ : β → ℂ → ι → ℂ} (ha : P.Data φ) (hb : P.Around φ) (v : β → ℝ)
  (hr : Tendsto r m (𝓝 0))
local notation "e" => surround m (P.atHeight v) r

omit [Fintype ι] in
include hr in
lemma tilt_disc : Tendsto (re ∘ Prod.snd - P.u ∘ Prod.fst) e (𝓝 0) := by
  refine (surround.tilt (z:=P.atHeight v) hr).congr' (.of_forall fun x => ?_)
  simp only [atHeight,point_re,Pi.sub_apply,comp_apply]

include ha hb hr
def Data.disc : L.ArcCenters e (B+1) y :=
  (ha.reindex surround.base).travel (hb.reindex surround.base) (tilt_disc v hr)

lemma Data.in_disc : (ha.disc hb v hr).Data (φ ∘ Prod.fst) ∧ (ha.disc hb v hr).Around (φ ∘ Prod.fst) :=
  ⟨Data.travels _ _ _,Around.travel _ _ _⟩

lemma Data.disc_place : (ha.disc hb v hr).atHeight (im ∘ Prod.snd) = Prod.snd := funext fun _ => point_re_im _

end Layout.ArcCenters
end Hilbert16.Flags


