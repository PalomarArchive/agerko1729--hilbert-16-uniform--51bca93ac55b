module

public import Hilbert16.Transfer.Clusters.Compensation

@[expose] public section

/-! Away from zero residual clock, compensated kernels are
finite exponential polynomials divided by a single power of the clock. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

structure Atom where
  exponent : ℝ
  degree : ℕ
  coeff : ℂ

def Atom.read (a : Atom) (z : ℂ) := a.coeff*z^a.degree*Complex.exp (-(a.exponent:ℂ)*z)
def totalAtoms (s : List Atom) (z : ℂ) := (s.map (fun a => a.read z)).sum
def multiply (u : ℂ) (s : List Atom) := s.map (fun a => {a with coeff := u*a.coeff})

lemma total_append (a b : List Atom) (z : ℂ) :
    totalAtoms (a++b) z = totalAtoms a z + totalAtoms b z := by simp [totalAtoms]

lemma total_mul (u : ℂ) (s : List Atom) (z : ℂ) :
    totalAtoms (multiply u s) z = u * totalAtoms s z := by
  induction s with
  | nil => simp [totalAtoms,multiply]
  | cons b s ih =>
    change (u*b.coeff*z^b.degree*Complex.exp (-(b.exponent:ℂ)*z)) + totalAtoms (multiply u s) z =
      u*(b.read z + totalAtoms s z)
    rw [ih,Atom.read]; ring

theorem polynomial (l : List Charge) : ∃ s, ∀ z, kernel l (0,z) = totalAtoms s z := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hn : l = []
    · exact ⟨[],fun _ => by simp [hn,kernel,totalAtoms]⟩
    by_cases hf : Flat l
    · refine ⟨[⟨Rates.key l,Rates.order l,((Rates.order l).factorial:ℂ)⁻¹⟩],fun z => ?_⟩
      rw [compensated hf,zero_mul,compensate_zero _ hn]
      simp only [totalAtoms,List.map_singleton,List.sum_singleton,Atom.read]
      ring
    let p := pivot hf
    obtain ⟨u,hu⟩ := ih _ (p.short p.low)
    obtain ⟨v,hv⟩ := ih _ (p.short p.high)
    have hi : p.den 0 ≠ 0 := by simpa [Pivot.den,value,sub_ne_zero] using p.lt.ne'
    let d := (p.den 0)⁻¹
    refine ⟨multiply d u ++ multiply (-d) v,fun z => ?_⟩
    rw [p.identity hi,Pivot.cut,hu,hv,total_append,total_mul,total_mul]
    unfold d
    ring

theorem fractions (l : List Charge) : ∃ s, ∀ H : ℂ, H ≠ 0 →
    compensate l H = totalAtoms s H / H^Rates.order l := by
  let r := l.map (fun u => (u.2,(0:ℝ)))
  obtain ⟨s,hs⟩ := polynomial r
  refine ⟨s,fun H hH => ?_⟩
  have he := dilation (c := 0) (d := H) (u := H) Prod.swap r (by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    simp [value]) 1
  have hr : r.map Prod.swap = l.map pure := by simp [r,List.map_map,Function.comp_def,pure]
  rw [hr,mul_one,hs,show Rates.order r=Rates.order l by simp [Rates.order,r]] at he
  exact (eq_div_iff (pow_ne_zero _ hH)).mpr ((mul_comm _ _).trans he.symm)

end Hilbert16.Transfer.Cluster

