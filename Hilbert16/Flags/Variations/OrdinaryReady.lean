module

public import Hilbert16.Flags.Variations.Tip

@[expose] public section

/-! Simple clean constraints at the ordinary end of a profile.
The independent coordinates of the flag are immaterial here. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def OrdinaryReady (y : Y) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OrdinaryReady y P ∧ D.Clean ∧ AnalyticAt ℂ D.centerValue y ∧
    D.centerValue y = 0 ∧ fderiv ℂ D.centerValue y (P.tipMap y v) ≠ 0

theorem OrdinaryReady.extend (h : P.OrdinaryReady y) (hc : D.Clean)
    (ha : AnalyticAt ℂ D.centerValue y) (he : D.centerValue y = 0)
    (hn : (P.motion L bg v).partialTip D y ≠ 0) : (P.step v D).OrdinaryReady y :=
  ⟨h,hc,ha,he,by rw [tipMap_apply L bg];exact hn⟩

theorem OrdinaryReady.solves (h : P.OrdinaryReady y) (x : X) (he : x.2 = y) :
    P.solves 0 x := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    refine ⟨ih h.1,?_⟩
    rw [zero_branch_eq h.2.1,he];exact h.2.2.2.1

theorem OrdinaryReady.same (h : P.OrdinaryReady y) {x x' : X} (he : x.2 = x'.2) :
    P.solves 0 x ↔ P.solves 0 x' := by
  induction P with
  | empty => rfl
  | step P v D ih =>
    simp only [Profile.solves,ih h.1,zero_branch_eq h.2.1,he]

theorem OrdinaryReady.tip_analytic (h : P.OrdinaryReady y) (w : Y) :
    AnalyticAt ℂ (P.motion L bg w).tip y := by
  induction P generalizing w with
  | empty => exact analyticAt_const
  | step P v D ih =>
    have hd (u : Y) : AnalyticAt ℂ (P.motion L bg u).tip y := ih h.1 u
    have ha (u : Y) : AnalyticAt ℂ ((P.motion L bg u).partialTip D) y :=
      (((h.2.2.1.fderiv.contDiffAt (n:=⊤)).clm_apply (hd u).contDiffAt)).analyticAt
    have hn : (P.motion L bg v).partialTip D y ≠ 0 := by
      have hn := h.2.2.2.2
      rw [tipMap_apply L bg] at hn
      exact hn
    exact (hd w).sub (((ha w).mul ((ha v).inv hn)).smul (hd v))


def OrdinaryGuard (y : Y) : Profile n ι → Prop
  | .empty => True
  | .step P v D => OrdinaryGuard y P ∧ D.Clean ∧ AnalyticAt ℂ D.centerValue y ∧
    fderiv ℂ D.centerValue y (P.tipMap y v) ≠ 0

theorem OrdinaryReady.guards (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (h : P.OrdinaryReady y) : ∀ᶠ z in 𝓝 y,P.OrdinaryGuard z := by
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step P v D ih =>
    have ha : AnalyticAt ℂ ((P.motion L bg v).partialTip D) y :=
      (((h.2.2.1.fderiv.contDiffAt (n:=⊤)).clm_apply (h.1.tip_analytic (L:=L) (bg:=bg) v).contDiffAt)).analyticAt
    have hn := h.2.2.2.2
    rw [tipMap_apply L bg] at hn
    filter_upwards [ih h.1,h.2.2.1.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with z hz ha hb
    exact ⟨hz,h.2.1,ha,by rw [tipMap_apply L bg];exact hb⟩

variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → Point n (ι → ℂ)} {t : E} {d : E}

theorem OrdinaryGuard.onTip (h : P.OrdinaryGuard (r t).2)
    (hg : DifferentiableAt ℝ (Prod.snd ∘ r) t)
    (hs : ∀ᶠ z in 𝓝 t,P.solves 0 (r z)) :
    P.OnTip L bg (r t).2 (fderiv ℝ (Prod.snd ∘ r) t d) := by
  induction P with
  | empty => trivial
  | step P v D ih =>
    have hn := h.2.2.2
    rw [tipMap_apply L bg] at hn
    exact (ih h.1 (hs.mono fun _ h => h.1)).of_solves d hn h.2.1 h.2.2.1.differentiableAt hg hs

theorem OrdinaryReady.follows (h : P.OrdinaryReady y) {m : Filter (κ × E)}
    {γ : κ → E → Point n (ι → ℂ)} {s : κ × E → ℂ} {i : Fin (n+1)}
    (hg : Sliding L i bg m γ) (hb : Tendsto (fun x => (uncurry γ x).2) m (𝓝 y))
    (hs : ∀ᶠ x in m,∀ᶠ t in 𝓝 x.2,P.solves 0 (γ x.1 t))
    (ho : ∀ᶠ x in m,Response.velocity γ d x - s x • v ∈ P.offsets) :
    TipFollowing m γ y s (P.motion L bg v) d := by
  refine hg.tip hb ?_ ho
  filter_upwards [hb.eventually (h.guards L bg),hg.smooth,hs] with x hx hg hs
  exact hx.onTip (r:=γ x.1) (t:=x.2) hg hs

end Hilbert16.Flags.Layout.Profile
