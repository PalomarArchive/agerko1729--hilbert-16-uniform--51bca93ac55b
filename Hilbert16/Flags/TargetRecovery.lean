module

public import Hilbert16.Flags.ActiveLimit
public import Hilbert16.Flags.IndependentTargets
public import Hilbert16.Flags.InteriorFilter

@[expose] public section

/-! Transport of core limits and whole-band recovery
from analytic auxiliary paths to the independent targets. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n k : ℕ}
  {L : Layout f l n} {A B U p : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y}
  {P : L.TargetFamily m B (Y := Y)}

def select (P : L.TargetFamily m B (Y := Y)) (x : β) := (x,P.place x)
lemma pad_ge (B : ℝ) (k : ℕ) : B ≤ pad B k := by unfold pad; linarith [Nat.cast_nonneg (α := ℝ) k]

namespace Tested
variable (T : P.Tested bg J K k A U p)
include T

lemma same_point : T.family.point T.line ∘ P.select =ᶠ[m] P.point := by
  filter_upwards [T.same] with x hx
  refine Prod.ext (funext fun i => ?_) hx.2.2
  change Complex.exp (L.path (T.family.a x) (T.family.b x) i (P.place x)) = _
  rw [hx.1,hx.2.1.path];rfl

lemma capture {S : β → Set ℂ} (h : ∀ᶠ x in m,P.place x ∈ S x) :
    Tendsto P.select m (T.family.points k S) := by
  intro s hs
  change ∀ᶠ x in m,P.select x ∈ s
  filter_upwards [T.stage,h,T.family.every.mp hs] with x ht hx hh
  exact hh _ hx ht

lemma zone (i : Fin (n+1)) (hs : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    Tendsto P.select m (T.family.points k (T.family.zone i)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.zone (T.family.D x) hu i).mpr
  rw [hx.1]
  exact ⟨⟨hu,hs.1.2⟩,hs.2⟩

lemma core (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i ε) :
    Tendsto P.select m (T.family.points k (T.family.core i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.core (T.family.D x) hu i he).mpr
  rw [hx.1]
  exact ⟨⟨hu,hs.1.2⟩,hs.2⟩

lemma collar (i : Fin (n+1)) (ε : ℝ)
    (hs : ∀ᶠ x in m,P.place x ∈ L.goodCollar (P.anchor x) (P.background x) i ε) :
    Tendsto P.select m (T.family.points k (T.family.collar i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (hx.2.1.collar (T.family.D x) hu i ε).mpr
  rwa [hx.1]

lemma active (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i ε) :
    Tendsto P.select m (T.family.points k (T.family.active i ε)) := by
  refine T.capture ?_
  filter_upwards [T.same,T.stage,hs] with x hx ht hs
  have hu := (T.family.back _ _).le.trans ht
  apply (Matches.active T.family x hx.2.1 hu i he).mpr
  rw [hx.1]
  refine ⟨⟨⟨hu,hs.1.1.2⟩,hs.1.2⟩,fun j hj h => ?_⟩
  exact hs.2 j hj ⟨⟨hs.1.1.1,h.1.2⟩,h.2⟩

lemma concentration {q : ℕ} {D : Tree n Y q} {S : β → Set ℂ}
    (ht : Tendsto (T.family.eval T.line D.root - D.centerValue ∘ T.line) (T.family.points k S) (𝓝 0))
    (hs : Tendsto P.select m (T.family.points k S)) :
    Tendsto (D.root ∘ P.point - D.centerValue ∘ P.ord) m (𝓝 0) :=
  (ht.comp hs).congr' (T.same_point.fun_comp (D.root - D.centerValue ∘ Prod.snd))

end Tested

variable [l.NeBot] [m.NeBot]

theorem interior {y : Y} (h : ∀ J ∈ 𝓝 y,∃ K ⊆ J,IsCompact K ∧ Nonempty (P.Attains bg K))
    (hs : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1) :
    Tendsto P.point m (L.interiorFilter bg y) := by
  rintro s ⟨J,hJ,d,hA⟩
  obtain ⟨K,hK,hc,⟨T⟩⟩ := h J hJ
  obtain ⟨A,hA,⟨S⟩⟩ := (hA.and (T.tested hc hK d (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩)).exists
  change ∀ᶠ x in m,P.point x ∈ s
  filter_upwards [S.same_point,(S.core _ ⟨one_pos,le_rfl⟩ hs).eventually (hA S.family S.inputs)] with x hx ht
  exact hx ▸ ht

theorem Attains.whole_limit {D : Tree n Y (n+1)} (h : P.Attains bg K) (hk : IsCompact K) (hj : K ⊆ J)
    (hp : 2 ≤ p) (ha : ∀ᶠ A in atTop,L.LimitAll k A bg J D le_rfl)
    (hs : ∀ᶠ A in atTop,∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p (Fin.last n)) :
    Tendsto (D.root ∘ P.point - D.centerValue ∘ P.ord) m (𝓝 0) := by
  obtain ⟨A,⟨T⟩,ha,hs⟩ := ((h.tested hk hj k ⟨hp,le_rfl⟩).and (ha.and hs)).exists
  exact T.concentration (ha T.family T.inputs).whole (T.zone _ hs)

end Hilbert16.Flags.Layout.TargetFamily

