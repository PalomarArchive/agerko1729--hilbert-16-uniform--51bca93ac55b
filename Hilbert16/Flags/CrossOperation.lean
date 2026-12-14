module

public import Hilbert16.Flags.CrossCollect

@[expose] public section

/-! Taylor expansion at the lower input gives the analytic
operation on clean trees even across two distinct inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
open Expansion Flags Generated TrialSegment
variable {n q : ℕ} {X Y I : Type} {l : Filter X} {x y : X → Point n Y}
  {W f g : X → ℂ} {D E : Tree n Y (q+1)} {V : Tree n Y q} {J : Set Y}
local notation "U" => Complex.re ∘ W

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I] [DecidableEq I]
    {T : I → Tree n Y (q+1)} {K S : Set (I → ℂ)} {F : (I → ℂ) → ℂ}

theorem Crossing.operation (hl : ∀ i,(T i).Legal J) (hd : ∀ i,(T i).Clean)
    (hh : ∀ i,Crossing x y W l (T i)) (hz : Tendsto U l atTop)
    (ht : MapsTo (tipFeed T) J S) (hF : AnalyticOnNhd ℂ F S) (hK : IsCompact K) (hk : K ⊆ S)
    (hv : ∀ᶠ u in l,feed (centers T) (y u) ∈ K) :
    Crossing x y W l (Tree.operation T hd F) := by
  have hd₀ : ∀ i,(centers T i).Clean := fun i => (hd i).2
  let H := fun w => Tree.operation (centers T) hd₀ (divided F w)
  have hH (w) : (H w).Legal J := legal_operation _ _ _ (fun i => (hl i).unroll.2 0) ht (analytic_divided hF w)
  let Q := local_terms T H hd
  let b := feed (centers T) ∘ y
  let z := feed T ∘ x - b
  let e := fun i u => z u i
  let a := fun w => mixedAt e ((H w).root ∘ y) w
  have hu := hz.eventually_ge_atTop 0
  have h₁ (v : (I → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ v K) : Subexponential l U (v ∘ b) := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
    exact .bounded (hv.mono fun _ h => hC _ h) hu
  have h₂ (i) : Released y W l (T i).increment (e i) := by
    let p : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact Released.increment (hh i) (hl i) (h₁ p (fun t _ => p.analyticAt t))
  have hr (w) : Released y W l (terms T H w) (a w) := by
    refine Released.mixed h₂ ?_ hu w
    rw [show H w = Tree.operation _ _ _ from rfl,operation_root]
    exact h₁ _ ((analytic_divided hF w).mono hk)
  change Released y W l (Q.collect (F ∘ feed T)) ((F ∘ feed T) ∘ x)
  refine Released.collect Q (fun w => legal_mixed T hl (hH w) w) hr fun d => ?_
  obtain ⟨u,hp,hg⟩ := exists_gap T hd
  obtain ⟨N,hN⟩ := exists_nat_gt (d/(u/2/2))
  have hn : d < N*(u/2/2) := (div_lt_iff₀ (by positivity)).mp hN
  refine ⟨short I N,?_,?_⟩
  · intro w hw
    obtain ⟨t,ht,hd⟩ := (Q.mem_index d w).mp hw
    exact terms_short T H hg hp (hn.trans_le (by gcongr; linarith)) ht hd
  have hs (i) : Estimate l U (e i) (u/2) := by
    have he : (T i).increment.support.cut (u/2) = ∅ := by
      ext t
      simp only [Support.mem_cut,Finset.notMem_empty,iff_false]
      exact fun h => (half_lt_self hp).not_ge ((hg i h.1).trans h.2)
    simpa only [he,Finset.sum_empty,sub_zero] using h₂ i (u/2)
  have hk' := taylor_estimate (b:=b) (z:=z) hz hK (hF.mono hk) hv (half_pos hp) hs hn
  have he (u) : taylor F (b u) (z u) N = (∑ w ∈ short I N,a w) u := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [a,mixedAt,comp_apply,H,operation_root]
    rfl
  have hf (u) : b u + z u = feed T (x u) := add_sub_cancel _ _
  simp only [he,hf] at hk'
  exact hk'

end Hilbert16.Transfer.Tree
