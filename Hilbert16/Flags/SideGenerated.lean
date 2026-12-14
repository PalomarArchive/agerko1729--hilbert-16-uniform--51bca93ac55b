module

public import Hilbert16.Flags.SideTree

@[expose] public section

/-! Convergent combinations on all moving sides. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}

def rawStack (h : q ≤ n+1) := fun j => coord (Y := Y) (down h j)

lemma rawStack_tail (h : q+1 ≤ n+1) :
    Fin.tail (rawStack (Y := Y) h) = rawStack ((Nat.le_succ _).trans h) := by
  funext j
  exact congrArg coord (down_succ h j)

lemma raw_first (h : q+1 ≤ n+1) (a : ℝ) :
    character (rawStack (Y := Y) h) (.ofAdd (Exponent.cons a 0)) = Expansion.weight (coord (top h)) (-a) := by
  funext x
  change Complex.exp (-∑ j, ofLex (Exponent.cons a 0) j • rawStack h j x) = _
  rw [Fin.sum_univ_succ]
  simp [Exponent.cons,Expansion.weight,Complex.real_smul,rawStack,down_zero]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P I : Type} [Fintype P] [Fintype I]
  {H : P → Space Y I ℂ → ℂ}

lemma generated_root (h : q ≤ n+1) (a : Generators q P I) :
    (Tree.generated h a H).root = fun x => a.read (character (rawStack h)) H x.2 x := by
  cases q with
  | zero =>
    have he : IsEmpty I := ⟨fun i => by
      have ht := a.pos i
      rw [Subsingleton.elim (a.step i) 0] at ht
      exact lt_irrefl _ ht⟩
    funext x
    change (∑ u, H u (x.2,0)) = ∑ u, character (rawStack h) (.ofAdd (a.shift u)) x *
      H u (x.2,a.inputs (character (rawStack h)) x)
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Subsingleton.elim (a.shift u) 0,Subsingleton.elim (a.inputs _ x) 0]
    simp
  | succ q => rfl

lemma side_generated_tail (h : q+1 ≤ n+1) (a : Generators (q+1) P I) (d : ℝ) :
    sideTail (top h) (Tree.generated h a H) d = fun x =>
      a.read (character (rawStack h)) H x.2 x - a.truncate (character (rawStack h)) H d x.2 x := by
  funext x
  unfold sideTail
  rw [Pi.sub_apply,generated_root,Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  change (Expansion.weight (coord (Y := Y) (top h)) (-t) *
    (if t ∈ range a.level then Tree.generated ((Nat.le_succ _).trans h) (a.child t) (a.fn H t) else 0).root) x = _
  simp only [ite_eq_left (a.mem_cut.mp ht).1,generated_root,Pi.mul_apply,Generators.term,
    remaining_character,rawStack_tail,raw_first]

variable (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) {J : Set Y}

lemma side_stack (h : q+1 ≤ n+1) : Generated.Separated (rawStack h) (L.sideFilter bg J (top h)) :=
  ⟨fun j => L.side_large bg J _ (down_le h j),fun j _ hj => L.side_separated bg J _ (down_lt _ hj) (down_le h j)⟩

theorem SideFit.generated (h : q+1 ≤ n+1) (a : Generators (q+1) P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) (hc : IsCompact J) :
    L.SideFit bg J (Tree.generated h a H) (top h) := by
  refine make fun d => ?_
  let e := Exponent.cons d (0 : Exponent q)
  have ht := a.transition_compact (character (rawStack h)) (L.side_stack bg h).small
    ha hc (L.side_mem bg J (top h)) d e le_rfl
  have hn : -e = Exponent.cons (-d) 0 := by
    apply neg_eq_of_add_eq_zero_left
    simp [e,← Exponent.cons_add]
  rw [hn,raw_first,neg_neg] at ht
  rw [side_generated_tail]
  refine ⟨0,?_⟩
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx
  rw [dist_zero_right,norm_mul,Expansion.norm_weight] at hx
  rw [Real.exp_sub,Real.exp_zero,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hx.le

theorem SideTree.generated (h : q ≤ n+1) (a : Generators q P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) : L.SideTree bg J (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.generated _ _ _ _ (fun _ hy => ha _ (hk hy)) hc,fun t => ?_⟩
    simp only [Tree.generated,Tree.next]
    split
    · exact ih _ _ fun _ hy => a.fn_analytic (ha _ hy) t
    exact SideTree.zero _ _ _ _

end Hilbert16.Flags.Layout



