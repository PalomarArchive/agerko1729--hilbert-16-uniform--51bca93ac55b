module

public import Hilbert16.Transfer.Generated.Extend

@[expose] public section

/-! Monomials on a band with moving ordinary arguments. The defects of
smaller scales use the costs for the current band. The buffer controls
growth of signed powers on that band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Gluing CauchyGreen Expansion Generated
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p drift}
  {i j : Fin (n+1)} {k : ℕ} {O : β → Set ℂ} {G : β × ℂ → ℂ}

lemma Regular.constant (v : ℂ) : T.Regular i k O (fun _ => v) :=
  .of_hol (Eventually.of_forall fun _ => analyticAt_const) (.bounded (Eventually.of_forall fun _ => le_refl ‖v‖))

variable [m.NeBot]

lemma regular_exp (hs : T.Smooth k O G) (hc : T.Costs i k O (delta G)) (hg : T.Growth i k O (Complex.exp ∘ G)) :
    T.Regular i k O (Complex.exp ∘ G) := by
  refine ⟨hs.mono (fun _ h => h.cexp),hg,(hc.mul hg).congr ?_⟩
  filter_upwards [hs] with x hx
  exact (dbar_exp (hx.differentiableAt one_ne_zero)).symm

lemma Regular.weight (h : T.Regular i k O G) (t : ℝ) (hg : T.Growth i k O (Expansion.weight G t)) :
    T.Regular i k O (Expansion.weight G t) := by
  have ht := (Regular.constant (t:ℂ)).mul h
  exact regular_exp ht.smooth ht.costs hg

variable (T)
lemma Z_regular [Driven drift] (hj : j ≤ i) (k) : T.Regular i k (T.zone i) (T.Z j) := by
  have ht := (T.sectors k i).trans (T.nested_log hj k)
  have hs : T.Smooth k (T.zone i) (T.logScale j) :=
    ((T.here _ _).filter_mono ht).mono fun x hx => (T.D x.1).smooth hx.1
  refine regular_exp hs (T.path_costs hj k) ⟨2,by norm_num,1,by norm_num,?_⟩
  have hm : ∀ᶠ x in T.points k (T.zone i), T.modulus j x ≤ T.modulus i x := by
    rcases hj.eq_or_lt with rfl | h
    · exact .of_forall fun _ => le_rfl
    simpa using (T.modulus_order h one_pos k).filter_mono (T.sectors k i)
  filter_upwards [hm,(T.log_error i k).filter_mono (T.sectors k i),T.re_exp i k] with x hm he hr
  change ‖T.Z j x‖ ≤ Real.exp (2*T.re i x+1)
  rw [← T.modulus_eq]
  refine hm.trans (Real.exp_le_exp.mpr ?_)
  linarith [(abs_le.mp he).2,Real.add_one_le_exp (T.val i x / 2)]

variable (c : Fin (n+1) → ℝ) {S : Finset (Fin (n+1))} {M : ℝ}

lemma layer_regular [Driven drift] (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i) (k) :
    T.Regular i k (T.zone i) (T.layer c S) := by
  have he : T.layer c S = ∑ j ∈ S, (fun _ => (c j:ℂ)) * T.Z j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine Regular.sum ?_ ((T.re_large i k).eventually_ge_atTop 0)
  intro j hj
  by_cases hv : c j = 0
  · rw [hv,Complex.ofReal_zero,show (fun _ : β × ℂ => (0:ℂ)) = 0 from rfl,zero_mul]
    exact Regular.zero
  exact (Regular.constant _).mul (T.Z_regular (hc j hj hv) k)

theorem charge_motion [Driven drift] (hA : 0 < A) (hc : ∀ j ∈ S, c j ≠ 0 → j ≤ i)
    (hh : T.Regular i k (T.zone i) G) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ M) (v : ℝ) :
    T.Regular i k (T.zone i) (Expansion.weight (T.layer c S+G) v) :=
  ((T.layer_regular c hc k).add hh ((T.re_large i k).eventually_ge_atTop 0)).weight _ (T.charge_growth c hA hc hb v)

theorem character_motion [Driven drift] (h : q+1 ≤ n+1) (hA : 0 < A) (e : Exponent (q+1)) (k) :
    T.Regular (top h) k (T.zone (top h)) (character (T.stack h) (.ofAdd e)) := by
  rw [T.extend_character,← add_zero (T.layer _ _)]
  exact T.charge_motion _ hA (fun _ _ hx => extend_le h e hx)
    Regular.zero (M := 0) (Eventually.of_forall fun _ => by simp) _

end Hilbert16.Flags.Layout.Moving
