module

public import Hilbert16.Transfer.Clusters.Extract

@[expose] public section

/-! Flat-cluster kernels have an entire expression in the residual
clock difference. This expression keeps all compensations intact. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

theorem dilation {d u : ℂ} (f : Charge → Charge) (l : List Charge)
    (h : ∀ a ∈ l, value (f a) d = value a c * u) (z : ℂ) :
    kernel l (c,u*z) = u^Rates.order l * kernel (l.map f) (d,z) := by
  induction l generalizing z with
  | nil => simp [kernel]
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hi (t) := ih (fun _ he => h _ (List.mem_cons_of_mem _ he)) t
    cases l with
    | nil => simp [Rates.order,ha,mul_assoc]
    | cons b l =>
      let k := b::l
      let F := fun t => kernel (a::k) (c,u*t)
      let G := fun t => u^k.length * kernel (f a::k.map f) (d,t)
      let T := fun t => u^k.length * kernel (k.map f) (d,t)
      have hf (t) : HasDerivAt F (T t-value (f a) d*F t) t := by
        refine ((differential a k c _).comp t ((hasDerivAt_id' t).const_mul u)).congr_deriv ?_
        unfold T F k
        rw [hi,ha,show Rates.order (b::l) = l.length from rfl,List.length_cons,pow_succ]
        ring
      have hg (t) : HasDerivAt G (T t-value (f a) d*G t) t := by
        exact ((differential (f a) (k.map f) d t).const_mul _).congr_deriv (by unfold G T; ring)
      exact uniqueness hf hg (by simp [F,G,k]) z

def pure (a : Charge) : Charge := (0,a.2)
def compensate (l : List Charge) (H : ℂ) := kernel (l.map pure) (H,1)

lemma compensate_hol (l : List Charge) (H : ℂ) : AnalyticAt ℂ (compensate l) H :=
  (entire (l.map pure) (H,1)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

theorem compensated (hf : Flat l) (c z : ℂ) :
    kernel l (c,z) = Complex.exp (-(Rates.key l:ℂ)*z)*z^Rates.order l*compensate l (c*z) := by
  let a := (Rates.key l,(0:ℝ))
  have hk : (l.map pure).map (·+a) = l := by
    rw [List.map_map]
    have he : (l.map ((·+a) ∘ pure)) = l.map id := by
      refine List.map_congr_left fun u hu => ?_
      ext <;> simp [pure,a,Rates.same hf hu]
    rw [he,List.map_id]
  have hi := shift (l.map pure) a c z
  rw [hk,show value a c = Rates.key l by simp [a,value]] at hi
  have he := dilation (c := c) (d := c*z) (u := z) id (l.map pure) (fun b hb => ?_) 1
  · simp only [mul_one,List.map_id,Rates.order,List.length_map] at he
    rw [hi,he,mul_assoc]
    rfl
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  simp [value,pure,mul_assoc]

lemma compensate_zero (l : List Charge) (hn : l ≠ []) :
    compensate l 0 = ((Rates.order l).factorial:ℂ)⁻¹ := by
  have he := dilation (d := (0:ℂ)) (c := 0) (u := 1) (fun _ => (0:Charge)) (l.map pure)
    (by intro b hb; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb; simp [value,pure]) 1
  have hl : (l.map pure).map (fun _ => (0:Charge)) = List.replicate (Rates.order l+1) 0 := by
    change (l.map pure).map (Function.const _ 0) = _
    rw [List.map_const,List.length_map]
    unfold Rates.order
    have := List.length_pos_of_ne_nil hn
    congr 1; omega
  rw [hl,repeated] at he
  simpa [compensate] using he

end Hilbert16.Transfer.Cluster

