module

public import Hilbert16.Flags.ArcOpen

@[expose] public section

/-! Local complex capture by reindexing the real
implicit germs over nearby complex places. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {γ : Type} {q : Filter γ} {π : γ → β}

def reindex (hπ : Tendsto π q m) : L.ArcCenters q B y :=
  ⟨P.a ∘ π,P.far.comp hπ,P.u ∘ π,hπ.eventually P.lower,P.val ∘ π,P.near.comp hπ⟩

lemma Data.reindex {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ} (ha : P.Data φ) (hπ : Tendsto π q m) :
    (P.reindex hπ).Data (φ ∘ π) :=
  ⟨hπ.eventually ha.analytic,hπ.eventually ha.real,hπ.eventually ha.center,fun j hj => (ha.negligible j hj).comp hπ⟩

lemma Around.reindex {P : L.ArcCenters m B y} {φ : β → ℂ → ι → ℂ} (ha : P.Around φ) (hπ : Tendsto π q m) :
    (P.reindex hπ).Around (φ ∘ π) := by
  obtain ⟨r,hr,K,hK,h⟩ := ha
  exact ⟨r,hr,K,hK,hπ.eventually h⟩

omit [Fintype ι] in
lemma re_hover (v : β → ℝ) : Tendsto (Prod.map id re) (hover m (P.atHeight v)) (hover m P.u) := by
  have he : re ∘ P.atHeight v = P.u := funext fun _ => point_re _ _
  simpa only [he] using hover.map (m := m) (z := P.atHeight v) continuous_re

variable {P bg w F φ} {v : β → ℝ} {c : ℝ} [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
  (hp : L.PivotProfile y bg (lift w) F c) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hb : P.Around φ) (hv : Tendsto v m (𝓝 0))
local notation "S" => P.provision bg w F φ 3
local notation "X" => P.scene bg S v
local notation "H" => P.equation bg w F φ

include hg hs hp hi ha hb hv

theorem Data.safe_local (hc : P.buffered bg w F φ v) :
    ∀ᶠ x in m,∀ᶠ s in 𝓝 (P.atHeight v x),Safe (H x) s := by
  let G := ha.nearby.reindex (P.re_hover v)
  let ψ := φ ∘ (Prod.fst : β × ℂ → β)
  let t := im ∘ (Prod.snd : β × ℂ → ℂ)
  have hψ : G.Data ψ := ha.localizes.reindex (P.re_hover v)
  have hψ' : G.Around ψ := (hb.localizes ha).reindex (P.re_hover v)
  have ht : Tendsto t (hover m (P.atHeight v)) (𝓝 0) := by
    refine hover.nearby (g := fun _ => im) (.of_forall fun _ => continuous_im.continuousAt) ?_
    exact hv.congr' (.of_forall fun _ => (point_im _ _).symm)
  have hpoint (p : β × ℂ) : G.atHeight t p = p.2 := point_re_im _
  obtain ⟨ε,he,hh⟩ := ha.padded_open hg hs hp hi hb hv hc
  have hr : G.buffered bg w F ψ t := by
    refine ⟨ε,he,hover.every.mpr ?_⟩
    filter_upwards [hh] with x hx
    filter_upwards [hx.2] with s hs
    rw [hpoint]
    exact hs
  have hu := (hψ.inside hg hs hp hi hψ' ht hr).1
  filter_upwards [hover.every.mp hu] with x hx
  filter_upwards [hx] with s hs
  rw [hpoint] at hs
  exact hs

end Hilbert16.Flags.Layout.ArcCenters


