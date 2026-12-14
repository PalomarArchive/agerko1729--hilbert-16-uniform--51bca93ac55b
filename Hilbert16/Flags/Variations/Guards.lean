module

public import Hilbert16.Flags.JointAccuracy
public import Hilbert16.Flags.ActiveSite

@[expose] public section

/-! A uniform order for returning to every previously solved
constraint at the restored target. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)

open Response
variable {A p B : ℝ}

def Guards (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι→ℝ) (A p : ℝ) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),P.Origin bg y T φ d → ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∃ H : Site L i (P.regained bg T i) T.place (T.part A p i δ),Active H bg (lift y)) ∧
      P.Guarded L bg i (P.regained bg T i) T.place (T.part A p i δ)

theorem Revisits.guards {bounds : ℝ → ℝ} (h : P.Revisits L bg y A p v D bounds) : P.Guards L bg y A p bounds := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun T φ hφ i => ?_⟩
  exact (h T φ hφ i).mono fun _ hs => ⟨hs.1,hs.2.1.1⟩

theorem empty_guards {bounds : ℝ → ℝ} [l.NeBot] {M:ℝ} (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
    (hs : ∀ᶠ c in 𝓝 (lift y),∀ j,L.dep j → bg j (star c) = conj (bg j c))
    (hM : L.Fixed M) (hA : M ≤ A) (hp : 2 ≤ p) :
    (Profile.empty : Profile n ι).Guards L bg y A p bounds := by
  refine ⟨1,one_pos,?_⟩
  intro β m B T φ h i
  let P : Profile n ι := .empty
  obtain ⟨C,hC⟩ := h.seed.recedes
  filter_upwards [TestPath.small_parameters one_pos] with δ hδ
  obtain ⟨H,hH⟩ := active_site hg hs hM hA h.target hC hp i hδ
  have he : T.point =ᶠ[T.part A p i δ] P.regained bg T i := by
    filter_upwards [h.target.reach.filter_mono TargetFamily.part_le] with x hx
    rw [hx.point]
    have hh := (Section.empty (L:=L) (bg:=bg) (q:=i.val+1) (u:=lowerPoint i (proposed bg T x))).canonical.eq_of_nhds
    change _ = L.jointPoint bg (T.anchor x) (T.place x,Profile.empty.restore L bg (i.val+1) (lowerPoint i (proposed bg T x)))
    rw [hh];rfl
  exact ⟨⟨_,reindex_active (z:=T.point) (t:=T.place) tendsto_id he .rfl hH⟩,trivial⟩

end Hilbert16.Flags.Layout.Profile

