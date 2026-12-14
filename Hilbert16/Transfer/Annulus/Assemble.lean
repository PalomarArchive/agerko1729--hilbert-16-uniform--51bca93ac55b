module

public import Hilbert16.Transfer.Annulus.Extract

@[expose] public section

/-! Finite endpoint polynomials in the attenuation variable. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Site (edge extra extra_nonneg common_le)
variable {L : Law I} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {ε μ : ℝ}
namespace Scene
variable (H : Scene L J ε μ) (out : Bool) (n : ℕ) (p : Path I) (i : Band L out n)
  {v : Args Y} {y : Y}

def eval (k : ℕ) (σ : Bool) (κ : ℝ) (y : Y) (q Q w z : ℂ) :=
  ∑ n∈Finset.range (k+1), (H.site σ y q Q).energy^n * H.pick out n σ κ y q Q w z

theorem assemble {κ : ℝ} (k : ℕ) (hw : w ∈ (L.G.region σ).region) (ho : out=false → w=q)
    (he : (H.site σ y q Q).atEnd out w) (hv : args out L.G.s y q Q w z ∈ box J L.G) :
    (H.site σ y q Q).V out k κ w z = H.eval out k σ κ y q Q w z := by
  classical
  let A := H.site σ y q Q
  let f := fun p => Gevrey.gate κ (L.index p)*A.term p w z
  let g := fun n p => if active L out n p then f p else 0
  have hp n : HasSum (g n) (A.energy^n * H.pick out n σ κ y q Q w z) := by
    let S := {p | active L out n p}
    have ht : HasSum (f ∘ Subtype.val : S → ℂ) _ := H.picked (κ:=κ) out n hw ho he hv
    exact (hasSum_subtype_iff_indicator.mp ht).congr_fun (by intro i; simp [Set.indicator,g,S])
  have hs := hasSum_sum (s:=Finset.range (k+1)) (fun n _ => hp n)
  refine (tsum_congr (fun p => ?_)).trans hs.tsum_eq
  let m := edge (L.level p) out
  change A.valueAt out k κ w z p = ∑ n∈Finset.range (k+1),g n p
  have hd (n) (hn : n ≠ m) : g n p = 0 := ite_eq_right (fun ht => hn ht.2.symm)
  by_cases hm : m ≤ k
  · rw [Finset.sum_eq_single m (fun n _ hn => hd n hn) (by simp [hm])]
    have hk := (common_le out _).trans hm
    change (if m ≤ k then A.gate k κ p*A.term p w z else 0)=_
    simp only [ite_eq_left hm,Site.gate,g,active,f,A,site,hk,m,and_true,ite_mul,zero_mul]
  rw [Finset.sum_eq_zero (fun n hn => hd n (by have := Finset.mem_range.mp hn; omega))]
  exact ite_eq_right hm

lemma read_hol (κ : ℝ) (hw : w ∈ (L.G.region σ).region)
    (hv : args out L.G.s y q Q w z ∈ box J L.G) : AnalyticAt ℂ (H.read out n σ κ y q Q w) z := by
  have ha : AnalyticAt ℂ (args out L.G.s y q Q w) z :=
    (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).prod analyticAt_const
  have hh (i) := (H.rows out n).hol σ i (w,args out L.G.s y q Q w z) ⟨hw,hv⟩
  unfold read Row.read Gevrey.truncate Gevrey.sum
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (analyticAt_const.mul ((hh i).comp_of_eq (analyticAt_const.prod ha) rfl))

end Scene
end Hilbert16.Transfer.Sector.Annulus
