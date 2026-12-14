module

public import Hilbert16.Transfer.Residue.Zone

@[expose] public section

/-! In a strip of bounded principal charge and slow charge
up to the reciprocal slope the degree bound depends only on
the principal charge. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
namespace Grid
variable {A T : ℝ} (R : Grid)
variable {H B : ℝ}

def nodes (A H B : ℝ) := {s : Node | s.1 ∈ R.S ∧ s.1.1 ≤ H ∧ R.shift s.1 ≤ B ∧ 2*A*s.2 ≤ s.1.1}

lemma finite_nodes (hA : 0 < A) (H B : ℝ) : (R.nodes A H B).Finite := by
  obtain ⟨m,hm⟩ := exists_nat_gt (H/(2*A))
  refine ((R.finite H B).prod (finite_Iio m)).subset ?_
  rintro ⟨a,n⟩ ⟨ha,hb,hc,hd⟩
  have ht : (n:ℝ) ≤ H/(2*A) := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hd.trans hb)
  exact ⟨⟨ha,hb,hc⟩,Nat.cast_lt.mp (ht.trans_lt hm)⟩

def cut (hA : 0 < A) (H B : ℝ) := (R.finite_nodes hA H B).toFinset

@[simp] lemma mem_cut (hA : 0 < A) (H B s) : s ∈ R.cut hA H B ↔ s ∈ R.nodes A H B :=
  Set.Finite.mem_toFinset _

def cost (hA : 0 < A) (n : ℕ) (δ : ℝ) : Cost A where
  N := n+1
  bonus := max 1 (2*(n+1)/(R.ω*δ))
  pos := hA
  count := Nat.succ_pos _
  large := le_max_left _ _

lemma distance_cost (hA : 0 < A) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hc : R.Good c)
    (hv : δ ≤ |c.im|) (ha : a ∈ R.S) (hb : b ∈ R.S) (hne : a ≠ b) :
    2*(R.cost hA n δ).N ≤ ‖value a c-value b c‖ * margin A * (R.cost hA n δ).bonus := by
  have hp := mul_pos R.pos hδ
  have hg := (mul_le_mul_of_nonneg_left hv R.pos.le).trans (R.gap ha hb hne hc.one)
  have he := (div_le_iff₀ hp).mp (le_max_right 1 (2*((n:ℝ)+1)/(R.ω*δ)))
  change 2*((n+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  refine he.trans ?_
  rw [mul_comm (max _ _)]
  exact mul_le_mul_of_nonneg_right (hg.trans (le_mul_of_one_le_right (norm_nonneg _) (margin_ge A)))
    (zero_le_one.trans (le_max_left _ _))

variable {R} {L : Letters I}

lemma multiplicity (hp : L.Positive (height 0) (2*A)) {w : List I} {s : Node}
    (hs : (basis s).Subperm (L.costs w)) : 2*A*s.2 ≤ s.1.1 := by
  rw [basis,List.replicate_succ] at hs
  obtain ⟨a,ha,ht⟩ := hp.spread w _ _ hs
  have he : a = s.1 := List.eq_of_mem_replicate (n := s.2+1) (by simpa only [List.replicate_succ] using ha)
  change _ ≤ (value a 0).re at ht
  simpa [value,he] using ht

lemma Good.safe (hc : R.Good c) (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (ha : a ∈ R.S) (hu : ‖value a c‖ ≤ A*(n+1)/2) (hl : ∀ b ∈ l, b ∈ R.S) :
    (R.cost hA n δ).Safe a c l := by
  exact ⟨by simpa [cost] using hu,fun b hb he => R.distance_cost hA n hδ hc hv (hl _ hb) ha he⟩

theorem Zone.select (hz : R.Zone A T c z) (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ) (hv : δ ≤ |c.im|)
    (hn : 2*H+1 ≤ A*(n+1)/2) (hb : B*‖c‖ ≤ 1) (he : H*z.re/2 ≤ B*(c*z).re)
    (hs : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) (w : List I) :
    Select (R.cost hA n δ) (R.cut hA H B) c z (H*z.re/2) (L.costs w) := by
  constructor
  · intro s ht
    obtain ⟨h₀,h₁,h₂,_⟩ := (R.mem_cut _ _ _ _).mp ht
    refine hz.1.safe hA hδ hv h₀ ?_ (hs.costs w)
    linarith [(hz.1.shape h₀).2,mul_le_mul_of_nonneg_right h₂ (norm_nonneg c)]
  intro s ht hd
  have ha := hs.costs w s.1 (ht.subset (by simp [basis]))
  have hm := hz.lower ha
  obtain ⟨hi,hj⟩ := R.positive ha
  refine (R.mem_cut _ _ _ _).mpr ⟨ha,?_,?_,multiplicity hp ht⟩
  · apply le_of_mul_le_mul_right _ hz.first
    linarith [mul_nonneg hj hz.second.le]
  apply le_of_mul_le_mul_right _ hz.second
  linarith [mul_nonneg hi hz.first.le]

end Grid
end Residue
end Hilbert16.Transfer.Cluster

