module

public import Hilbert16.Flags.Variations.OrdinaryRoot
public import Hilbert16.Flags.ProfileLocal
public import Hilbert16.Flags.Intrinsic.NearestGerm

@[expose] public section

/-! Solve the clean terminal equations by the analytic scalar
implicit-function theorem. Local uniqueness in the full latent
span identifies each section with the canonical nearest solution. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

variable {x : Point n (ι→ℂ)} {s : Point n (ι→ℂ) → (ι→ℂ)}

lemma OrdinaryReady.lift (h : (P.step v D).OrdinaryReady x.2)
    (hs : P.Section L bg 0 x x.2 s) (ha : AnalyticAt ℂ s x) :
    ∃ b,(P.step v D).Section L bg 0 x x.2 b ∧ AnalyticAt ℂ b x := by
  let K := pivot L bg 0 D v s
  have he : K = D.centerValue ∘ s ∘ uncurry (shift v) := OrdinaryReady.pivot_eq h.2.1 _ _
  have hx : shift v x 0 = x := by simp [shift]
  have hl : AnalyticAt ℂ (D.centerValue ∘ s) x := h.2.2.1.comp_of_eq ha hs.base
  have hk : AnalyticAt ℂ K (x,0) := by
    rw [he,← comp_assoc];exact hl.comp_of_eq (shift_analytic _ _) hx
  have hz : K (x,0) = 0 := by
    rw [he]
    change D.centerValue (s (shift v x 0)) = 0
    rw [hx,hs.base];exact h.2.2.2.1
  have hd : HasDerivAt (shift v x) (0,v) 0 := by
    have hv := ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x.2
    rw [one_smul] at hv
    exact (hasDerivAt_const _ _).prodMk hv
  have hv := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hx.symm
  have hw : x.2 = (s ∘ shift v x) 0 := by rw [comp_apply,hx,hs.base]
  have hf := h.2.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hw
  have hh : P.OrdinaryGuard (s x) := by
    rw [hs.base];exact (h.1.guards L bg).self_of_nhds
  have hn : deriv (fun t => K (x,t)) 0 ≠ 0 := by
    rw [he]
    change deriv (D.centerValue ∘ s ∘ shift v x) 0 ≠ 0
    rw [hf.deriv,hh.derivative ha.differentiableAt hs.near,hs.base]
    exact h.2.2.2.2
  obtain ⟨g,hg⟩ := ImplicitJet.regular hk hz hn
  have hu : P.Section L bg 0 (shift v x 0) x.2 s := by rwa [hx]
  refine ⟨_,hu.extend hg.value hg.analytic.continuousAt (hg.unique.mono fun _ h => h.trans eq_comm),?_⟩
  have h₁ : AnalyticAt ℂ (fun a => shift v a (g a)) x :=
    (shift_analytic _ _).comp (analyticAt_id.prod hg.analytic)
  exact ha.comp_of_eq h₁ (by rw [hg.value,hx])

theorem OrdinaryReady.section (h : P.OrdinaryReady x.2) :
    P.Section L bg 0 x x.2 (P.restore L bg 0) ∧ AnalyticAt ℂ (P.restore L bg 0) x := by
  suffices ∃ s,P.Section L bg 0 x x.2 s ∧ AnalyticAt ℂ s x by
    obtain ⟨s,hs,ha⟩ := this
    exact ⟨hs.congr hs.canonical,ha.congr hs.canonical.symm⟩
  induction P with
  | empty => exact ⟨_,Section.empty,analyticAt_snd⟩
  | step P v D ih =>
    obtain ⟨s,hs,ha⟩ := ih h.1
    exact h.lift hs ha

theorem OrdinaryReady.analytic (h : P.OrdinaryReady y) : AnalyticAt ℂ (P.ordinary L bg) y :=
  (h.section (x:=(0,y)) (L:=L) (bg:=bg)).2.comp (analyticAt_const.prod analyticAt_id)

theorem OrdinaryReady.value (h : P.OrdinaryReady y) : P.ordinary L bg y = y :=
  (h.section (x:=(0,y)) (L:=L) (bg:=bg)).1.base

end Hilbert16.Flags.Layout.Profile
