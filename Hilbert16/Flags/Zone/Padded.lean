module

public import Hilbert16.Flags.Zone.Preserved
public import Hilbert16.Flags.PartDiscs

@[expose] public section

/-! Carrying independent target tests to nearby places, including
a slightly longer real interval. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
def backOne (P : L.TargetFamily m B (Y:=Y)) : L.TargetFamily m (B+1) (Y:=Y) :=
  ⟨P.anchor,P.place,P.far,P.lower.mono (fun _ h => by linarith),P.background,P.ord⟩

def Attains.backOne [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
    (S : P.Attains bg K) : P.backOne.Attains bg K :=
  ⟨S.test,S.line,S.real,S.control,S.margin,S.matchAt⟩

lemma back_active {e : ℝ} {z : ℂ} {a : α} {b : Fin (n+1) → ℂ → ℂ}
    (h : z ∈ L.targetActive a b A B p i e) : z ∈ L.targetActive a b A (B+1) p i e := by
  have ht : -B ≤ z.re := h.1.1.1
  exact ⟨⟨⟨by linarith,h.1.1.2⟩,h.1.2⟩,fun j hj hu => h.2 j hj ⟨⟨ht,hu.1.2⟩,hu.2⟩⟩

variable {ι : Type} [Fintype ι] [l.NeBot] {P : L.TargetFamily m B (Y:=ι → ℂ)}
  {V : L.TargetFamily s (B+1) (Y:=ι → ℂ)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {K J : Set (ι → ℂ)}
  {π : γ → β} (hπ : Tendsto π s m)
  (S : P.Attains bg K) (T : V.Attains bg J)
  (h : (P.backOne.reindex hπ).MotionGap V ((P.backOne.reindex hπ).heightPow d))
  (hv : Tendsto (fun x => (P.place x).im) m (𝓝 0))
include hπ S T h hv

theorem MotionGap.carry_back {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in s,P.place (π x) ∈ L.targetCore (P.anchor (π x)) (P.background (π x)) B i ε →
      V.place x ∈ L.targetCore (V.anchor x) (V.background x) (B+1) i t := by
  filter_upwards [h.carry_core (hv.comp hπ) (S.backOne.reindex hπ) T ht he i] with x hx hu
  have hb : -B ≤ (P.place (π x)).re := hu.1.1
  apply hx
  exact ⟨⟨show -(B+1) ≤ (P.place (π x)).re by linarith,hu.1.2⟩,hu.2⟩

theorem MotionGap.part {t : Filter γ} (ht : t ≤ s) {e e' : ℝ}
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (h₀ : Tendsto π t (P.part A p i e)) : t ≤ V.part A q i e' := by
  have hu : Tendsto id t s := tendsto_id.mono_left ht
  let X := (P.backOne.reindex hπ).reindex hu
  have hx : X.MotionGap (V.reindex hu) (X.heightPow d) := h.reindex hu
  refine le_inf ht (le_principal_iff.mpr (hx.active ((hv.comp hπ).comp hu)
    ((S.backOne.reindex hπ).reindex hu) (T.reindex hu) hA hp hq hd he he' ?_))
  exact h₀.eventually (part_here.mono fun _ h => back_active h)

end Hilbert16.Flags.Layout.TargetFamily
