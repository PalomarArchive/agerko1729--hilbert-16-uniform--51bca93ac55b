module

public import Hilbert16.Transfer.Sector.TaylorLog

@[expose] public section

/-! Logarithm of a finite expansion with no constant term.
A word of positive degrees contributes at its total degree. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}
namespace Series
variable (u : ℕ → ℂ) (k j : ℕ)

abbrev Word := Σ n : ℕ, Fin n → ℕ
def words (k : ℕ) : Finset Word :=
  (Finset.range (k+1)).sigma fun n => Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 k)
def degree (a : Word) := ∑ i,a.2 i
def term (u : ℕ → ℂ) (a : Word) := ((-1:ℂ)^(a.1+1)/a.1) * ∏ i,u (a.2 i)
def cut (j : ℕ) := (words j).filter (fun a => degree a=j)
def coeff (u : ℕ → ℂ) (j : ℕ) := ∑ a∈cut j,term u a
def positive (u : ℕ → ℂ) (k : ℕ) (x : ℂ) := ∑ j∈Finset.Icc 1 k,x^j*u j
def eval (u : ℕ → ℂ) (k : ℕ) (x : ℂ) := ∑ j∈Finset.range (k+1),x^j*u j

lemma mem {a : Word} : a∈words k ↔ a.1 ≤ k ∧ ∀ i,1 ≤ a.2 i ∧ a.2 i ≤ k := by
  simp [words,Fintype.mem_piFinset]

lemma filter_eq (h : j ≤ k) : cut j = (words k).filter (fun a => degree a=j) := by
  ext a
  simp only [cut,Finset.mem_filter,mem]
  constructor
  · rintro ⟨⟨he,hp⟩,hv⟩
    exact ⟨⟨he.trans h,fun i => ⟨(hp i).1,(hp i).2.trans h⟩⟩,hv⟩
  rintro ⟨⟨_,hp⟩,hv⟩
  have he : a.1 ≤ degree a := by
    unfold degree
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hp i).1)
  have hh (i) : a.2 i ≤ degree a := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨⟨he.trans_eq hv,fun i => ⟨(hp i).1,(hh i).trans_eq hv⟩⟩,hv⟩

lemma polynomial (x : ℂ) : Complex.logTaylor (k+1) (positive u k x) =
    ∑ a∈words k,x^degree a*term u a := by
  rw [words,Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)

  rw [positive,Finset.sum_pow',Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [degree,term,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

lemma firstTerms (x : ℂ) : eval (coeff u) k x =
    ∑ a∈words k,if degree a ≤ k then x^degree a*term u a else 0 := by
  trans ∑ j∈Finset.range (k+1), ∑ a∈words k, if degree a=j then x^j*term u a else 0
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have he := Finset.mem_range.mp hj
    rw [coeff,filter_eq k j (by omega),Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

lemma eval_eq (x : ℂ) : eval u k x = u 0 + positive u k x := by
  have he : Finset.range (k+1)=insert 0 (Finset.Icc 1 k) := by ext; simp; omega
  rw [eval,he,Finset.sum_insert (by simp),pow_zero,one_mul]; rfl

lemma coeff_zero : coeff u 0 = 0 := by
  refine Finset.sum_eq_zero (fun a ha => ?_)
  have ht := ((mem 0).mp (Finset.mem_filter.mp ha).1).1
  simp [term,show a.1=0 by omega]

end Series
end Hilbert16.Transfer.Sector.LogCircle
