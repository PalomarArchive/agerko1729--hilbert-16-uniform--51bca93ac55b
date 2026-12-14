module

public import Hilbert16.Flags.TrialRates

@[expose] public section

/-! A tilt of the background by at most δ changes each
logarithmic path by O(Λδ) as long as Λδ vanishes. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {q : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i j : Fin (n+1)} (P : L.TargetFamily m B (Y := Y))

def reindex {π : γ → β} (hπ : Tendsto π q m) : L.TargetFamily q B (Y := Y) :=
  ⟨P.anchor ∘ π,P.place ∘ π,P.far.comp hπ,hπ.eventually P.lower,P.background ∘ π,P.ord ∘ π⟩

variable {P} (h : P.ForwardBounds i)
include h

lemma ForwardBounds.reindex {π : γ → β} (hπ : Tendsto π q m) : (P.reindex hπ).ForwardBounds i :=
  ⟨fun j => (h.grows j).comp hπ,fun j hj => hπ.eventually (h.sorted j hj),
    fun j k hj hk => (h.chain j k hj hk).comp_tendsto hπ,fun j hj => (h.size j hj).comp_tendsto hπ⟩

variable {δ : β → ℝ}

lemma ForwardBounds.smaller (hj : j ≤ i) : (P.speed j * δ) =O[m] (P.speed i * δ) := by
  refine (IsBigO.of_bound' ?_).mul (isBigO_refl δ m)
  filter_upwards [h.sorted j hj,(h.grows j).eventually_ge_atTop 0] with x hu hp
  rwa [Real.norm_of_nonneg hp,Real.norm_of_nonneg (hp.trans hu)]

lemma ForwardBounds.constant (j : Fin (n+1)) : δ =O[m] (P.speed j * δ) := by
  have hu := (isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (h.grows j)
  exact (hu.isBigO.mul (isBigO_refl δ m)).congr_left fun _ => one_mul _

omit h in
private lemma exp_difference {f g : β → ℂ} (ht : Tendsto (g-f) m (𝓝 0)) :
    ((Complex.exp ∘ g) - (Complex.exp ∘ f)) =O[m] ((Complex.exp ∘ f) * (g-f)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ht.norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)] with x hx
  rw [Pi.sub_apply] at hx
  have he : Complex.exp (g x) - Complex.exp (f x) = (Complex.exp (g x-f x)-1)*Complex.exp (f x) := by
    rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]
  simp only [Pi.mul_apply,Pi.sub_apply,comp_apply,he,norm_mul]
  exact (mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_one_le hx) (norm_nonneg _)).trans_eq (by ring)

variable {U : L.TargetFamily m B (Y := Y)}

theorem ForwardBounds.difference
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) (hj : j ≤ i) :
    (U.path j - P.path j) =O[m] (P.speed j * δ) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hh : L.dep j
    · have ht (k) : (fun x => (L.coeff j k:ℂ)*(Complex.exp (U.path k x)-Complex.exp (P.path k x))) =O[m] (P.speed j * δ) := by
        by_cases hk : L.coeff j k = 0
        · simp only [hk,Complex.ofReal_zero,zero_mul];exact isBigO_zero _ _
        have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hh)
        have he := hl.le.trans hj
        have hf := ih k hl he
        have hu := (hf.trans (h.smaller he)).trans_tendsto hd
        have hv := (exp_difference hu).trans ((h.size k he).mul hf)
        have hw : (P.weight k*(P.speed k*δ)) =O[m] (P.speed j * δ) := by
          rw [← mul_assoc]
          exact (h.chain j k hh hk).mul (isBigO_refl δ m)
        exact (hv.trans hw).const_mul_left _
      have he := (IsBigO.sum (s := Finset.univ) fun k _ => ht k).add ((hb j hh).trans (h.constant j))
      refine he.congr_left fun x => ?_
      simp only [Pi.sub_apply,Finset.sum_apply,path]
      rw [L.path_rule (P.anchor x) (P.background x) j,L.path_rule (U.anchor x) (U.background x) j]
      simp only [rule,hh,ite_true,mul_sub,Finset.sum_sub_distrib]
      abel
    refine (isBigO_zero (P.speed j * δ) m).congr_left fun x => ?_
    simp only [Pi.sub_apply,path,ha,hp,L.free_path_independent _ _ (P.background x) _ hh,sub_self]

end Hilbert16.Flags.Layout.TargetFamily
