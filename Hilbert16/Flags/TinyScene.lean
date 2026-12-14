module

public import Hilbert16.Flags.Zone.Compared
public import Hilbert16.Flags.LayerGap
public import Hilbert16.Flags.Sampling

@[expose] public section

/-! Exponential errors in a scalar implicit solution pass through
the analytic background and all lower levels of the test. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {P Q R : L.TargetFamily m B (Y:=Y)}

lemma Shift.symm (h : P.Shift Q d) : Q.Shift P d :=
  ⟨h.anchor.symm,h.place.symm,fun i => (h.speed i).symm,by rw [h.place];exact h.height,fun j hj => by
    have hh := (h.bound j hj).neg_left
    simpa only [h.place,neg_sub] using hh⟩

lemma Shift.trans (h : P.Shift Q d) (g : Q.Shift R d) : P.Shift R d :=
  ⟨g.anchor.trans h.anchor,g.place.trans h.place,fun i => (g.speed i).trans (h.speed i),h.height,fun j hj => by
    have ht := g.bound j hj
    rw [h.place] at ht
    have hh := h.bound j hj
    rw [h.place] at hh
    simpa only [sub_add_sub_cancel] using ht.add hh⟩

end Hilbert16.Flags.Layout.TargetFamily

open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable (U : Tree n (ι → ℂ) (n+1)) (i : Fin (n+1)) (d : ℕ)

variable (v : β → ℝ) (A p : ℝ) (k : ℕ)

open Expansion

omit [Fintype ι] in
lemma scene_scalar (S T : β → ℂ → ℂ) (x : β) (ht : S x (P.atHeight v x) = T x (P.atHeight v x)) :
    (P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v).point x =
    (P.scene bg (fun x => prolong (φ x) (lift w) (T x)) v).point x := by
  simp only [scene_input,input,prolong,ht]

lemma scene_trial (x : β) :
    (P.scene bg (P.layer bg w φ U i d) v).point x = L.trialPoint bg (lift w)
      ((P.scene bg (P.provision bg w U.root φ d) v).point x) (P.adjustment bg w φ U i d x (P.atHeight v x)) := by
  rw [scene_input,scene_input,input,input,L.joint_trial]
  rfl

lemma scene_layer (S : β → ℂ → ℂ) (x : β) (ht : S x (P.atHeight v x) = P.layerShift bg w φ U i d x (P.atHeight v x)) :
    (P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v).point x = (P.scene bg (P.layer bg w φ U i d) v).point x := by
  rw [scene_input,scene_input,input,input,P.layer_eq]
  simp only [prolong,ht]

variable {P bg w φ U i d v}
local notation "Ω" => (fun S : β → ℂ → ℂ => P.scene bg (fun x => prolong (φ x) (lift w) (S x)) v)

lemma scene_tiny {q : Filter β} {S T : β → ℂ → ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (ha : Tendsto (Ω S).ord q (𝓝 (lift y))) (hb : Tendsto (Ω T).ord q (𝓝 (lift y)))
    (he : Decays q (height i ∘ (Ω S).point) (fun x => T x (P.atHeight v x)-S x (P.atHeight v x))) :
    (Ω S).TinyMove (Ω T) q i := by
  obtain ⟨t,ht,C,hC⟩ := he
  refine ⟨rfl,rfl,fun j hj _ => ?_⟩
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj).contDiffAt (n:=1)).exists_lipschitzOnWith
  let D := (K:ℝ)*‖lift w‖
  refine ⟨t,ht,D+C,?_⟩
  filter_upwards [hC,ha.eventually hJ,hb.eventually hJ] with x hx ha hb
  have hh := hK.dist_le_mul _ hb _ ha
  rw [dist_eq_norm,dist_eq_norm] at hh
  refine hh.trans ?_
  rw [add_sub_assoc,Real.exp_add]
  have hu : ‖(Ω T).ord x-(Ω S).ord x‖ = ‖lift w‖ * ‖T x (P.atHeight v x)-S x (P.atHeight v x)‖ := by
    change ‖(_+_ • lift w)-(_+_ • lift w)‖ = _
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,mul_comm]
    rfl
  rw [hu,← mul_assoc]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)) hx (norm_nonneg _) (Real.exp_pos _).le

end Hilbert16.Flags.Layout.ArcCenters


