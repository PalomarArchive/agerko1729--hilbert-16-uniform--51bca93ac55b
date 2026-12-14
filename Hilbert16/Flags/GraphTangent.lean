module

public import Hilbert16.Flags.RegisterInverse

@[expose] public section

/-! Ordinary tangent fields of an implicit graph. Their
components are functions of the restored ambient point.
At depth zero the ordinary analytic derivative suffices. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

open scoped Classical
structure GraphTangent (n : ℕ) (ι : Type) where
  tip : (ι → ℂ) → ι → ℂ
  row : ℕ → ι → Point n (ι→ℂ) → ℂ

namespace GraphTangent
variable (T : GraphTangent n ι) (L bg) {q : ℕ} {K : Set (ι → ℂ)}

def atTip (g : Y → ℂ) (y : Y) := fderiv ℂ g y (T.tip y)

def sense : ℕ → (Ω) → Ω
  | 0,G => fun a => T.atTip (fun y => G (a.1,y)) a.2
  | q+1,G => ∑ k,T.row q k * Response.sense L bg (0,Pi.single k 1) G

theorem zero (q) : T.sense L bg q 0 = 0 := by
  cases q with
  | zero => ext; simp [sense,atTip]
  | succ q => simp only [sense,Response.sense_zero,mul_zero,Finset.sum_const_zero]

variable {T L bg} {C : L.Register bg y}

theorem terminal (ht : AnalyticOnNhd ℂ T.tip K) :
    C.panel.Differentiates K (T.sense L bg) T.atTip 0 := by
  intro D hD
  cases D with
  | pair F =>
    let V : Tree n Y 0 := .pair fun σ => T.atTip (F σ)
    have hV : V.Legal K := by
      intro σ z hz
      exact (((hD.legal σ z hz).fderiv.contDiffAt (n:=⊤)).clm_apply (ht z hz).contDiffAt).analyticAt
    refine ⟨V,⟨hV,C.fields_zero⟩,rfl,fun hc => ⟨?_,rfl,trivial⟩⟩
    exact congrArg T.atTip hc

theorem stable (h : ∀ k,T.row q k ∈ C.panel.fields (q+1)) {F : Point n (ι→ℂ) → ℂ}
    (hf : F ∈ C.panel.fields (q+1)) : T.sense L bg (q+1) F ∈ C.panel.fields (q+1) := by
  refine (C.panel.fields _).sum_mem fun k _ => (C.panel.fields _).mul_mem (h k) (C.sense hf _)

end GraphTangent
end Hilbert16.Flags.Layout
