module

public import Hilbert16.Transfer.Annulus.Majorant

@[expose] public section

/-! Summable budgets for the unary transport words, including
the differentiated logarithms. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

variable {L : Law I} {δ : ℂ} {a : I → ℂ} {ε μ : ℝ}

def symbol (I : Type) : Unit ⊕ Unit ⊕ I ≃ Act I where
  toFun | .inl _ => .bend | .inr (.inl _) => .lower | .inr (.inr i) => .add i
  invFun | .bend => .inl () | .lower => .inr (.inl ()) | .add i => .inr (.inr i)
  left_inv := by rintro (_|_|_) <;> rfl
  right_inv := by rintro (_|_|_) <;> rfl

def consume (a : I → ℂ) (δ : ℂ) : Act I → ℂ | .bend => δ | .add i => a i | .lower => 1
def amp (a : I → ℂ) (δ : ℂ) (p : Path I) := (p.map (fun j => consume a δ j.1)).prod

structure Budget (L : Law I) (ε μ : ℝ) where
  V : I → ℝ
  nonneg : ∀ i,0 ≤ V i
  sums : Summable V
  bound : ∑' i,V i ≤ 1/8
  pos : 0 < ε
  small : ε ≤ 1
  rich : 0 ≤ μ

namespace Budget
variable (B : Budget L ε μ) (p : Path I)

def charge : Act I → ℝ | .add i => B.V i | _ => 1/16
def weight (p : Path I) := (p.map (fun j => B.charge j.1)).prod
def ticket := 16*Real.exp (μ*(1+L.G.D))
include B in
lemma ticket_one : 1 ≤ ticket (L:=L) (μ:=μ) := by
  have hh := B.rich; unfold ticket; linarith [Real.one_le_exp (by positivity : 0 ≤ μ*(1+L.G.D))]

lemma charge_nonneg (u : Act I) : 0 ≤ B.charge u := by cases u <;> simp [charge,B.nonneg]
lemma weight_nonneg : 0 ≤ B.weight p := Cluster.word_nonneg (fun j : Step I => B.charge_nonneg j.1) p

lemma paid : Summable B.weight ∧ ∑' p,B.weight p ≤ 2 := by
  let t := (1/16:ℝ)+(1/16+∑' i,B.V i)
  have hb : HasSum B.charge t := by
    apply (symbol I).hasSum_iff.mp
    exact HasSum.sum (by simp [symbol,charge,comp_def]) (HasSum.sum (by simp [symbol,charge,comp_def]) B.sums.hasSum)
  have ho : HasSum (fun _ : Bool => (1:ℝ)) 2 := by simpa using hasSum_fintype (fun _ : Bool => (1:ℝ))
  have hu := Cluster.positive_mul hb ho B.charge_nonneg (fun _ => zero_le_one)
  simp only [mul_one] at hu
  have hr : t*2 ≤ 1/2 := by unfold t; linarith [B.bound]
  have ha := Root.Twig.word_sum _ (fun j : Step I => B.charge_nonneg j.1) hu (by linarith)
  exact ⟨ha.summable,ha.tsum_eq.le.trans ((inv_anti₀ (by norm_num : (0:ℝ) < 1/2) (by linarith)).trans_eq (by norm_num))⟩

structure Ready (a : I → ℂ) (δ : ℂ) : Prop where
  bend : ‖δ‖*Real.exp (μ*(1+L.G.D)) ≤ ε*(1/16)
  add : ∀ i, ‖a i‖*Real.exp (μ*L.cost i) ≤ ε*B.V i

abbrev T (_B : Budget L ε μ) := ticket (L:=L) (μ:=μ)
def total := B.T^drops p*B.weight p
lemma total_pos : 0 ≤ B.total p := mul_nonneg (pow_nonneg (zero_le_one.trans B.ticket_one) _) (B.weight_nonneg p)
def load (L : Law I) (μ : ℝ) (a : I → ℂ) (δ : ℂ) (p : Path I) := ‖amp a δ p‖*Real.exp (μ*L.extent p)
lemma load_pos : 0 ≤ load L μ a δ p := by unfold load; positivity

variable {B} (h : B.Ready a δ)
include h
lemma Ready.fit (hp : L.Good p) :
    load L μ a δ p ≤ B.total p ∧ (p ≠ [] → load L μ a δ p ≤ ε*B.total p) := by
  induction p with
  | nil => simp [load,amp,Law.extent,total,drops,weight]
  | cons j p ih =>
    obtain ⟨u,o⟩ := j
    specialize ih hp.1
    have he : load L μ a δ ((u,o)::p) ≤ ε*B.total ((u,o)::p) := by
      have hu : 0 ≤ ε := B.pos.le
      have hh (u) : load L μ a δ ((u,o)::p) =
          (‖consume a δ u‖*Real.exp (μ*L.price u))*load L μ a δ p := by
        simp only [load,amp,Law.extent,List.map_cons,List.prod_cons,norm_mul,Nat.cast_add,mul_add,Real.exp_add]; ring
      rw [hh]
      cases u with
      | add i =>
        refine (mul_le_mul (h.add i) ih.1 (load_pos _) (mul_nonneg hu (B.nonneg i))).trans_eq ?_
        simp only [total,drops,weight,List.map_cons,List.prod_cons,charge]; ring
      | bend =>
        simp only [consume,Law.price,Nat.cast_add,Nat.cast_one]
        refine (mul_le_mul h.bend ih.1 (load_pos _) (by positivity)).trans_eq ?_
        simp only [total,drops,weight,List.map_cons,List.prod_cons,charge]; ring
      | lower =>
        have hn : p ≠ [] := by intro he; have hd := hp.2.1.2; simp [he,logs] at hd
        refine (mul_le_mul_of_nonneg_left (ih.2 hn) (by positivity)).trans_eq ?_
        simp only [consume,Law.price,Nat.cast_add,Nat.cast_one,norm_one,total,drops,weight,List.map_cons,
          List.prod_cons,charge,pow_succ,T,ticket]; ring
    exact ⟨he.trans (mul_le_of_le_one_left (B.total_pos _) B.small),fun _ => he⟩

end Budget
end Hilbert16.Transfer.Sector.Annulus
