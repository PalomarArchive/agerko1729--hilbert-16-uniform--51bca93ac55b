module

public import Hilbert16.Flags.Intrinsic.Columns

@[expose] public section

/-! Differentiating a real line in the terminal projection
gives the formal constrained slope. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {P : Profile n ι}
    {D : Tree n (ι→ℂ) (n+1)} {y : ι→ℝ} {v : ι→ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Y" => (ι→ℂ)
local notation "c" => Complexify.lift y

theorem OrdinaryReady.ordinary_slope (h : P.OrdinaryReady c) (ha : AnalyticAt ℂ D.centerValue c) :
    HasDerivAt (fun t : ℝ => D.centerValue (P.ordinary L bg (c+t • v))) ((P.motion L bg v).partialTip D c) 0 := by
  let p : Point n Y := (0,c)
  let b := P.restore L bg 0
  obtain ⟨hs,hb⟩ := h.section (L:=L) (bg:=bg) (x:=p)
  have he : b p = c := hs.base
  have hg : P.OrdinaryGuard (b p) := by rw [he];exact (h.guards L bg).self_of_nhds
  have h' := hg.derivative hb.differentiableAt hs.near (0,v)
  rw [he,tipMap_apply L bg] at h'
  let q (t : ℝ) : Point n Y := (0,c+t • v)
  have hq : q 0=p := by simp [p,q]
  have hd : HasDerivAt q (0,v) 0 := by
    have hh := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add c
    rw [one_smul] at hh
    exact (hasDerivAt_const _ _).prodMk hh
  have hh := (hb.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hd hq.symm
  have h₀ : c = (b ∘ q) 0 := by rw [comp_apply,hq,he]
  have hu := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hh h₀
  change HasDerivAt _ (fderiv ℂ D.centerValue c (fderiv ℂ b p (0,v))) _ at hu
  rw [h'] at hu
  exact hu

theorem Columns.ordinary_slope (C : P.Columns E) {w : E} (h : P.OrdinaryReady c)
    (he : C.prj c=incline E w) (ha : AnalyticAt ℂ D.centerValue c) (u : E) :
    HasDerivAt (fun t : ℝ => D.centerValue (C.embed L bg y (incline E (w+t • u))))
      ((P.motion L bg (C.inc (incline E u))).partialTip D c) 0 := by
  simp only [Columns.embed,comp_apply,Columns.window,he,map_add,add_sub_cancel_left,map_smul]
  have hu (t : ℝ) : C.inc (t • incline E u)=t • C.inc (incline E u) :=
    (C.inc.restrictScalars ℝ).map_smul _ _
  simp only [hu]
  exact h.ordinary_slope ha

end Hilbert16.Flags.Layout.Profile
