module

public import Hilbert16.Transfer.Clusters.Cone

@[expose] public section

/-! A word indexes successive applications of the scalar differential
operator to a monomial. Each inserted letter consumes one power of
the state and supplies a left charge, right charge and state degree. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

def linear (c : ℂ) : Charge →+ ℂ := {
  toFun := fun a => value a c
  map_add' := fun a b => value_add a b c
  map_zero' := value_zero c
}

def height (c : ℂ) : Charge →+ ℝ := Complex.reCLM.toLinearMap.toAddMonoidHom.comp (linear c)

structure Letters (I : Type*) where
  damp : Charge
  left : I → Charge
  right : I → Charge
  degree : I → ℕ

namespace Letters
variable (L : Letters I)

def order (L : Letters I) : List I → ℕ
  | [] => 1
  | i::w => L.order w-1+L.degree i

def charge (w : List I) := (w.map L.left).sum
def lead (w : List I) := L.order w • L.damp + L.charge w
def rest (L : Letters I) : List I → List Charge
  | [] => []
  | i::w => (L.lead w::L.rest w).map (·+L.right i)
def costs (w : List I) := L.lead w::L.rest w

@[simp] lemma charge_cons (i) (w) : L.charge (i::w) = L.left i + L.charge w := rfl

@[simp] lemma rest_length (w) : (L.rest w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [rest,ih]

lemma shifted (i : I) (w : List I) (x : Charge) :
    (L.costs (i::w)).map (·+x) = (L.lead (i::w)+x) :: (L.costs w).map (·+(L.right i+x)) := by
  simp [costs,rest,List.map_map,Function.comp_def,add_assoc]

structure Positive (H : Charge →+ ℝ) (A : ℝ) : Prop where
  damp : 0 ≤ H L.damp
  left : ∀ i, 0 ≤ H (L.left i)
  right : ∀ i, 0 ≤ H (L.right i)
  fast : ∀ i, 2*A ≤ H (L.left i) + H (L.right i)

namespace Positive
variable {L} {H : Charge →+ ℝ} {A : ℝ} (h : L.Positive H A)
include h

lemma charge (w : List I) : 0 ≤ H (L.charge w) := by
  induction w with
  | nil => simp [Letters.charge]
  | cons i w ih => rw [charge_cons,map_add]; exact add_nonneg (h.left i) ih

lemma head (w : List I) : H (L.charge w) ≤ H (L.lead w) := by
  rw [lead,map_add,map_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg h.damp _)

lemma first (w : List I) : 0 ≤ H (L.lead w) := (h.charge w).trans (h.head w)

theorem spaced (w : List I) (x : Charge) {a : Charge} {k : List Charge}
    (hk : (a::k).Sublist ((L.costs w).map (·+x))) :
    ∃ u ∈ a::k, A*k.length + H x ≤ H u ∧ 2*A*k.length+H x ≤ H u + H (L.charge w) := by
  induction w generalizing x a k with
  | nil =>
    have he : a::k = [L.lead []+x] := by simpa [costs,rest] using hk
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    refine ⟨_,List.mem_cons_self,?_⟩
    simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_add,map_add]
    constructor <;> linarith [h.first [],h.charge []]
  | cons i w ih =>
    rw [shifted,List.cons_sublist_cons'] at hk
    rcases hk with hk|⟨rfl,hk⟩
    · obtain ⟨u,hu,h₁,h₂⟩ := ih _ hk
      rw [map_add] at h₁ h₂
      rw [charge_cons,map_add]
      exact ⟨u,hu,by linarith [h.right i],by linarith [h.left i,h.right i]⟩
    cases k with
    | nil =>
      refine ⟨_,List.mem_cons_self,?_⟩
      simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_add,map_add]
      constructor <;> linarith [h.first (i::w),h.charge (i::w)]
    | cons b k =>
      obtain ⟨v,hv,_,h₂⟩ := ih _ hk
      let a := L.lead (i::w)+x
      have ha : H (L.charge (i::w))+H x ≤ H a := by unfold a; rw [map_add]; linarith [h.head (i::w)]
      have he : 2*A*(b::k).length+H x ≤ H v + H (L.charge (i::w)) := by
        rw [map_add] at h₂
        rw [List.length_cons,Nat.cast_add,Nat.cast_one,charge_cons,map_add]
        linarith [h.fast i]
      rcases le_total (H a) (H v) with hh|hh
      · exact ⟨v,List.mem_cons_of_mem _ hv,by linarith,he⟩
      exact ⟨a,List.mem_cons_self,by linarith,by linarith⟩

theorem spread (w : List I) (a k) (hk : (a::k).Subperm (L.costs w)) :
    ∃ u ∈ a::k, A*k.length ≤ H u := by
  obtain ⟨m,hm,he⟩ := hk
  cases m with
  | nil => simpa using hm.length_eq
  | cons b l =>
    have hh : (b::l).Sublist ((L.costs w).map (·+0)) := by simpa using he
    obtain ⟨u,hu,h₁,_⟩ := h.spaced w 0 hh
    have hl : l.length = k.length := by simpa using hm.length_eq
    exact ⟨u,hm.mem_iff.mp hu,by simpa [hl] using h₁⟩

end Positive
end Letters
end Hilbert16.Transfer.Cluster

