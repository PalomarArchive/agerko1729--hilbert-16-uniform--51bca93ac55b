module

public import Hilbert16.Interior.Monomials
public import Hilbert16.Interior.Anchored

@[expose] public section

/-! # Independent graph and field of the additive annular rule -/

namespace Hilbert16.Interior.Additive.Annulus

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {Q : Type} {m n : ℕ}

abbrev Info (Q : Type) (m n : ℕ) := Ordinary Q m × Amplitudes n × ℝ

variable (S : Profile m) (E : Profile n) (β : Amplitudes n)

def coeff (w : Info Q m n × Plane) : Arg Q m n :=
  let v := affine (w.1.2.2,w.2)
  ((w.1.1.1,(ListData.slow S).coeff w.1.1.2 v),(ListData.quick E β).coeff w.1.2.1 v,v)

def velocity (f : KernelArg (Ordinary Q m) n → ℝ) (a : Info Q m n) (t z : ℝ) :=
  let u := (a.1.1,(ListData.slow S).val a.1.2 a.2.2 t)
  f (u,(ListData.quick E β).val a.2.1 a.2.2 t,z) - f (u,0,z)

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : KernelArg (Ordinary Q m) n → ℝ}

theorem analytic_coeff {w : Info Q m n × Plane} (h : Positive (w.1.2.2,w.2)) :
    AnalyticAt ℝ (coeff S E β) w := by
  have hx : AnalyticAt ℝ (fun v : Info Q m n × Plane => v.1.1) w := analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun v : Info Q m n × Plane => v.1.2) w := analyticAt_snd.comp analyticAt_fst
  have hv := h.analytic.comp_of_eq ((analyticAt_snd.comp hy).prod analyticAt_snd) rfl
  have hs := ((ListData.slow S).analytic_coeff h.corner w.1.1.2).comp_of_eq
    ((analyticAt_snd.comp hx).prod hv) rfl
  have he := ((ListData.quick E β).analytic_coeff h.corner w.1.2.1).comp_of_eq
    ((analyticAt_fst.comp hy).prod hv) rfl
  exact ((analyticAt_fst.comp hx).prod hs).prod (he.prod hv)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
theorem field_eq {a : Info Q m n} {u v : ℝ} (h : Positive (a.2.2,u,v)) {t : ℝ} (ht : t ∈ Time) (z : ℝ) :
    (kernel S E β).field f (coeff S E β (a,u,v),t,z) = (v-u)*velocity S E β f a (u+(v-u)*t) z := by
  let w := affine (a.2.2,u,v)
  have hi := h.corner.pos.trans_le (h.corner.line_mem ht).1
  have hs := (ListData.slow S).identity h a.1.2 hi
  have he := (ListData.quick E β).identity h a.2.1 hi
  change powers S _ w (line w t) = _ at hs
  change quick E β _ w (line w t) = _ at he
  simp only [Residual.field,kernel,coeff,zero_mul,sub_zero]
  dsimp only [w] at hs he
  rw [hs,he,h.width_eq,h.line_eq]
  rfl

variable {K : Set Q} {ρ R d : ℝ} {S E β} (A : Kit f K d ρ R S E β)

def Kit.slowCap (_ : Kit f K d ρ R S E β) := d/Real.exp ‖S.r‖
def Kit.fastCap := A.G.cap/Real.exp ‖β‖

theorem Kit.slow_pos : 0 < A.slowCap := div_pos A.slowPos (Real.exp_pos _)
theorem Kit.fast_pos : 0 < A.fastCap := div_pos A.G.pos (Real.exp_pos _)

variable (O : Domain Q) (δ : ℝ)

def Kit.dom : Domain (Arg Q m n × ℝ) :=
  inputBox (both (O.pull Prod.fst (fun _ => analyticAt_fst))
    ((ampBox A.slowCap).pull Prod.snd (fun _ => analyticAt_snd))) A.fastCap A.G.cap A.low δ

theorem Kit.mem_dom (x : Arg Q m n × ℝ) : x ∈ (A.dom O δ).U ↔
    x.1.1.1 ∈ O.U ∧ ‖x.1.1.2‖ < A.slowCap ∧ ‖x.1.2.1‖ < A.fastCap ∧
    x.1.2.2 ∈ (domain A.low δ).U ∧ |x.2| < A.G.cap := by
  unfold dom
  rw [mem_inputBox _ A.fast_pos A.G.pos,mem_both]
  simp only [Domain.pull,mem_preimage,mem_ampBox A.slow_pos,and_assoc]

theorem Kit.admissible (hO : O.U ⊆ K) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    {x : Arg Q m n × ℝ} (hx : x ∈ (A.dom O δ).U) : At S E β A.G x.1 ∧ |x.2| < A.G.cap := by
  obtain ⟨ho,hs,he,hv,hz⟩ := (A.mem_dom O δ x).mp hx
  have hl := ((mem_domain _ _ hd).mp hv).1
  exact ⟨⟨corner A.positive.le hd hd' hv,hO ho,(le_div_iff₀ (Real.exp_pos _)).mp hs.le,
    (le_div_iff₀ (Real.exp_pos _)).mp he.le,fun i => (A.slope i).trans
    (mul_le_mul_of_nonneg_right hl.le (E.positive i).le)⟩,hz⟩

end
end Hilbert16.Interior.Additive.Annulus
