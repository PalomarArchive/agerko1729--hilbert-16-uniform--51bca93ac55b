module

public import Hilbert16.Transfer.Tree.Universal

@[expose] public section

/-! The outermost function of a transfer is holomorphic.
A null tree then vanishes at every central target. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}


lemma ray_zone (i : Fin (n+1)) {u : ℝ} (hu : -B ≤ u) : (u:ℂ) ∈ D.zone i := by
  have hs := D.ray_sector i hu
  exact D.zone_of hs ((div_nonneg (D.nonneg hs) two_pos.le).trans
    ((D.strip i _ hs).lower p D.exponent (D.ray_margin i hu)))

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout
open Set Filter Topology Transfer
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {A B U p : ℝ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}

def HoloAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (V : Point n Y → ℂ) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
      ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord V)) x.2

variable {L} {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p}
  {D : Tree n Y (n+1)} {ord : β × ℂ → Y}

theorem FitsAll.zero_roots (hf : L.FitsAll A bg J D le_rfl) (hl : D.Legal J)
    (hi : T.Inputs bg J K ord) (hh : L.HoloAll A bg J D.root) (hn : D.Null J) (v : β → ℝ)
    (hv : ∀ᶠ x in m, T.eval ord D.root (x,0) = v x) (hs : ∀ᶠ x in m, T.stage 0 x ≤ 0) :
    ∀ᶠ x in m, (T.D x).ZeroRoot (T.bands ord J D x) (v x) := by
  let R := T.bands ord J D
  have he := (T.match_bands D J ord).root
  have hr := (hf T hi).regular
  have ha := hh T hi
  rw [← he] at hr ha hv
  filter_upwards [hf.expands hl hi,hr.fixed,T.fixed ha,T.every.mp ha,hv,hs] with x he hr ha ha' hv hs
  refine ⟨he,trivial,Tree.null_bands hn _,ha,hr.growth,fun u hu => ?_,hv⟩
  have ht := hs.trans hu
  have h := ha' (u:ℂ) ((T.D x).ray_zone _ ((T.back 0 _).le.trans ht)) ht
  exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt u)

end Hilbert16.Flags.Layout
