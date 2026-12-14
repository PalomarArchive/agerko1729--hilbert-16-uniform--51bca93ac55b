module

public import Hilbert16.Transfer.Clusters.Alphabet

@[expose] public section

/-! Iterations of the transport equation for a linearizing
coordinate. The binary vertex represents multiplication
by the resonant correction to the growth rate. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


inductive Twig (I : Type) where
  | seed : Twig I
  | alter : Twig I → Twig I
  | force : I → Twig I → Twig I
  | branch : I → Twig I → Twig I → Twig I

namespace Twig
abbrev Letter (I : Type) := Unit ⊕ Unit ⊕ I ⊕ I
abbrev Cases (I : Type) := Unit ⊕ Twig I ⊕ (I × Twig I) ⊕ ((I × Twig I) × Twig I)

def fold : Cases I → Twig I
  | .inl _ => seed
  | .inr (.inl p) => alter p
  | .inr (.inr (.inl (i,p))) => force i p
  | .inr (.inr (.inr ((i,p),q))) => branch i p q

def out : Twig I → Cases I
  | seed => .inl ()
  | alter p => .inr (.inl p)
  | force i p => .inr (.inr (.inl (i,p)))
  | branch i p q => .inr (.inr (.inr ((i,p),q)))

def rollout : Cases I ≃ Twig I where
  toFun := fold
  invFun := out
  left_inv := by rintro (_ | p | ⟨i,p⟩ | ⟨⟨i,p⟩,q⟩) <;> rfl
  right_inv := by intro p; cases p <;> rfl

def code : Twig I → List (Letter I)
  | seed => [.inl ()]
  | alter p => .inr (.inl ()) :: code p
  | force i p => .inr (.inr (.inl i)) :: code p
  | branch i p q => .inr (.inr (.inr i)) :: (code p ++ code q)

def push : Letter I → List (Twig I) → List (Twig I)
  | .inl _,l => seed::l
  | .inr (.inl _),p::l => alter p :: l
  | .inr (.inr (.inl i)),p::l => force i p :: l
  | .inr (.inr (.inr i)),p::q::l => branch i p q :: l
  | _,_ => []

lemma decode (p : Twig I) (l : List (Twig I)) : p.code.foldr push l = p::l := by
  induction p generalizing l <;> simp [code,push,List.foldr_append, *]

lemma injective : Injective (code (I:=I)) := by
  intro p q h; simpa [decode] using congrArg (fun l => l.foldr push []) h

lemma series {V : Twig I → ℂ} {a b c : ℂ}
    (ha : HasSum (fun w => V (alter w)) a)
    (hb : HasSum (fun w : I × Twig I => V (force w.1 w.2)) b)
    (hc : HasSum (fun w : (I × Twig I) × Twig I => V (branch w.1.1 w.1.2 w.2)) c) :
    HasSum V (V seed + (a + (b+c))) := by
  apply rollout.hasSum_iff.mp
  exact HasSum.sum (by simp [rollout,comp_def,fold]) (HasSum.sum ha (HasSum.sum hb hc))

def charge (h : I → ℝ) : Letter I → ℝ
  | .inl _ => 1/8
  | .inr (.inl _) => 1/8
  | .inr (.inr (.inl i)) => h i
  | .inr (.inr (.inr i)) => h i

def weight (h : I → ℝ) (w : Twig I) := (w.code.map (charge h)).prod

@[simp] lemma weight_seed (h : I → ℝ) : weight h seed = 1/8 := by simp [weight,code,charge]
@[simp] lemma weight_change (h : I → ℝ) (w : Twig I) : weight h (alter w) = 1/8*weight h w := rfl
@[simp] lemma weight_force (h : I → ℝ) (w : Twig I) (i : I) : weight h (force i w) = h i * weight h w := rfl
@[simp] lemma weight_branch (h : I → ℝ) (w u : Twig I) (i : I) :
    weight h (branch i w u) = h i * weight h w * weight h u := by simp [weight,code,charge,mul_assoc]

variable {a : ℝ}

lemma word_sum (h : I → ℝ) (hp : ∀ i, 0 ≤ h i) (ha : HasSum h a) (hb : a < 1) :
    HasSum (fun l : List I => (l.map h).prod) (1-a)⁻¹ := by
  have hs := Cluster.summable_words hp ha hb
  apply List.equivSigmaTuple.symm.hasSum_iff.mp
  have ht := List.equivSigmaTuple.symm.summable_iff.mpr hs
  convert ht.hasSum using 1
  symm
  rw [ht.tsum_sigma]
  change (∑' n,∑' u : Fin n → I,((List.ofFn u).map h).prod) = _
  simp only [(Cluster.tuple_sum hp ha _).tsum_eq]
  exact (hasSum_geometric_of_lt_one (ha.nonneg hp) hb).tsum_eq

theorem total (h : I → ℝ) (hp : ∀ i, 0 ≤ h i) (ha : HasSum h a) (hb : a ≤ 1/8) :
    (∀ p, 0 ≤ weight h p) ∧ Summable (weight h) ∧ ∑' p,weight h p ≤ 2 := by
  have hh (i) : 0 ≤ charge h i := by rcases i with (_|_|i|i) <;> simp [charge,hp]
  have ht : HasSum (charge h) (1/8 + (1/8 + (a+a))) :=
    HasSum.sum (by simp [comp_def,charge]) (HasSum.sum (by simp [comp_def,charge]) (HasSum.sum ha ha))
  have hu := word_sum _ hh ht (by linarith)
  refine ⟨fun _ => Cluster.word_nonneg hh _,hu.summable.comp_injective injective,?_⟩
  refine (tsum_comp_le_tsum_of_inj hu.summable (Cluster.word_nonneg hh) injective).trans ?_
  rw [hu.tsum_eq]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (by linarith)).trans_eq (by norm_num)

end Twig
end Hilbert16.Transfer.Sector.Root

