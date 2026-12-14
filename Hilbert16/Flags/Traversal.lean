module

public import Hilbert16.Flags.PrimaryProbe
public import Hilbert16.Flags.TravelProbe
public import Hilbert16.Flags.JourneyRay
public import Hilbert16.Flags.TravelRing

@[expose] public section

/-! An error smaller than every inverse power of the first
scale on the real ray. A regular analytic target common
to the two sides need only be specified near the terminal band. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}



structure Traversal (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  legal : D.Legal J
  travel : T.Travel W X D le_rfl
  ends : ∃ K ⊆ J, T.Endpoints X K
  similar : T.Similar W
  weights : T.Weights W
  selections : T.Selections W (journey X J D)
  side : ∀ᶠ x in T.points 0 (T.zone 0),(X 0 x).1 0 = T.Z 0 x

def surveyed (D : Tree n Y (n+1)) (u : Exponent (n+1)) :=
  products W (coefficients u) (Fin.last n) * (D.root ∘ X (n+1))

variable {T W X} [m.NeBot]
    (h : T.Traversal W X J D) (hv : Tree.Lead J D u g d)
include h hv

theorem Traversal.compare (hp : T.TerminalProbe F G)
    (hg : ∀ σ,Tendsto (fun x => (g σ (X 0 x).2 + F x)*G x) (T.points 0 (T.zone 0)) (𝓝 (c σ))) :
    c true = c false ∧ Tendsto ((surveyed W X D u+F)*G) (T.points d (T.core (Fin.last n) 1)) (𝓝 (c true)) := by
  obtain ⟨K,hK,ho⟩ := h.ends
  refine h.travel.test h.legal hK ho h.similar h.weights h.selections hp ?_ hv
  intro σ
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/2),tiny] with ε he hε
  have hu : T.half 0 (T.collar 0 ε) 0 (if σ then 1 else -1) ≤ T.points 0 (T.zone 0) :=
    inf_le_left.trans (T.collar_zone 0 0 hε)
  refine ((hg σ).mono_left hu).congr' ?_
  filter_upwards [h.side.filter_mono hu,T.terminal_sign (ord:=fun x => (X 0 x).2) σ he] with x hx hs
  change decide (0 ≤ (T.Z 0 x).im) = σ at hs
  change _ = (g (decide (0 ≤ ((X 0 x).1 0).im)) (X 0 x).2+F x)*G x
  rw [hx,hs]

theorem Traversal.precision (hh : T.Regular 0 0 (T.zone 0) (-F))
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = F x) (k : ℕ) :
    Tendsto ((surveyed W X D u - F)*T.Z 0 ^ k) (T.points d (T.core (Fin.last n) 1)) (𝓝 0) := by
  rw [sub_eq_add_neg]
  refine (h.compare hv (T.primary_pow _ hh k) (c:=fun _ => 0) (fun σ => tendsto_const_nhds.congr' ?_)).2
  filter_upwards [he σ] with x hx
  simp [hx]

theorem Traversal.accurate (hh : T.Regular 0 0 (T.zone 0) (-F))
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = F x)
    {z : β → ℝ} (hz : ∀ᶠ x in m,T.stage d x ≤ z x) :
    ∀ᶠ x in m, ‖surveyed W X D u (x,z x) - F (x,z x)‖ ≤ ‖T.Z 0 (x,z x)‖⁻¹ := by
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ z hz
  have hc := (h.precision hv hh he 1).comp (ht.mono_right inf_le_left)
  filter_upwards [hc.norm.eventually_le_const (show ‖(0:ℂ)‖ < 1 by simp)] with x hx
  rw [← one_div,le_div_iff₀ (norm_pos_iff.mpr (T.primary_ne _))]
  simpa only [comp_apply,pow_one,Pi.mul_apply,Pi.sub_apply,norm_mul] using hx


end Hilbert16.Flags.Layout.Moving
