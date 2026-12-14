module

public import Hilbert16.Flags.RawArray
public import Hilbert16.Flags.Convolution

@[expose] public section

/-!
# Convolution commutes with taking the formal array

Extra parent pairs that occur only in the actual supports
contribute zero in the coefficient ring. In particular no
exact or formal cancellation alters this identity.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Transfer.Tree
open Flags Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Type*} [CommRing R] (φ : Read J R)

theorem formal_pair {F : Bool → Y → ℂ} (h : (pair (n := n) F).Legal J) :
    (pair (n := n) F).formal φ = Series.single 0 (φ.map (F true)) := by
  refine Series.ext fun e => ?_
  have he : e = 0 := Subsingleton.elim _ _
  rw [formal_coeff φ h,he]
  simp [toList,array,sideArray]

theorem formal_tip {F : Y → ℂ} (h : AnalyticOnNhd ℂ F J) :
    (tip (n := n) F).formal φ = Series.single 0 (φ.map F) := by
  exact formal_pair φ (F := fun _ => F) (fun _ => h)

theorem children_subset {D : Tree n Y (q+1)} (h : D.Legal J) :
    (D.formal φ).children ⊆ D.support.set := by
  intro a ha
  by_contra hn
  apply Series.mem_children.mp ha
  rw [formal_child φ h,h.unroll.1 _ hn,formal_zero]

theorem formal_product {D E : Tree n Y q} (hf : D.Legal J) (hg : E.Legal J) :
    (D.product E).formal φ = D.formal φ * E.formal φ := by
  induction q with
  | zero =>
    obtain ⟨f⟩ := D
    obtain ⟨g⟩ := E
    change (pair (f*g)).formal φ = _
    have hp : (pair (n := n) (f*g)).Legal J := hf.product hg
    rw [formal_pair φ hp,formal_pair φ hf,formal_pair φ hg,Series.single_mul_single,zero_add,
      Pi.mul_apply,φ.mul (hf true) (hg true)]
  | succ q ih =>
    suffices hs : ∀ a, ((D.product E).formal φ).child a = (D.formal φ * E.formal φ).child a by
      exact Series.ext fun e => by simpa using congrArg (fun x : Series q R => x.coeff (tail e)) (hs (head e))
    intro a
    rw [formal_child φ (hf.product hg),Series.child_mul]
    let F := fun p : ℝ × ℝ => (D.next p.1).product (E.next p.2)
    let I := D.support.pairs E.support a
    change (sum I F).formal φ = _
    have hl (p) : (F p).Legal J := (hf.unroll.2 _).product (hg.unroll.2 _)
    rw [formal_sum φ _ (fun p _ => hl p)]
    have he (p) : (F p).formal φ = (D.formal φ).child p.1 * (E.formal φ).child p.2 := by
      rw [formal_child φ hf,formal_child φ hg]
      exact ih (hf.unroll.2 _) (hg.unroll.2 _)
    simp_rw [he]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hu,hv,hw⟩ := Series.mem_childPairs.mp hp
      exact (Support.mem_pairs _ _).mpr ⟨children_subset φ hf hu,children_subset φ hg hv,hw⟩
    intro p hp hn
    by_cases hu : (D.formal φ).child p.1 = 0
    · rw [hu,zero_mul]
    have hv : (E.formal φ).child p.2 = 0 := by
      by_contra hv
      exact hn (Series.mem_childPairs.mpr ⟨Series.mem_children.mpr hu,Series.mem_children.mpr hv,
        ((Support.mem_pairs _ _).mp hp).2.2⟩)
    rw [hv,mul_zero]

theorem formal_values_zero {D : Tree n Y q} (h : D.Legal J) :
    D.formal (Read.values J) = 0 ↔ ∀ w y, y ∈ J → D.array w y = 0 := by
  rw [← Series.array_eq_zero_iff]
  constructor
  · intro he w y hy
    exact congrFun ((formal_array _ h w).symm.trans (he w)) ⟨y,hy⟩
  intro he w
  rw [formal_array _ h w]
  exact funext fun y => he w _ y.2

theorem formal_germ_zero {D : Tree n Y q} (h : D.Legal J) (ho : IsOpen J) (hc : IsPreconnected J)
    {b : Y} (hb : b ∈ J) : D.formal (Read.germ b hb) = 0 ↔ ∀ w y, y ∈ J → D.array w y = 0 := by
  rw [← Series.array_eq_zero_iff]
  have he (w) : (D.formal (Read.germ b hb)).array w = 0 ↔ D.array w =ᶠ[𝓝 b] 0 := by
    rw [formal_array _ h w]
    simp only [Read.germ,dite_eq_left (h.analytic_array w b hb),AnalyticGerm.of_eq_zero]
  simp_rw [he]
  exact ⟨fun h' w _ hy => (h.analytic_array w).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hb (h' w) hy,
    fun h' w => (ho.eventually_mem hb).mono fun _ hy => h' w _ hy⟩

end Hilbert16.Transfer.Tree
