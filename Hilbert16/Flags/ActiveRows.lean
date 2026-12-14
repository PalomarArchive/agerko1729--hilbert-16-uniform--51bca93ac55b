module

public import Hilbert16.Flags.ActiveBand
public import Hilbert16.Flags.Delay

@[expose] public section

/-! Growth and regularity on the portions used for gluing. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Gluing CauchyGreen
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i : Fin (n+1)} {δ : ℝ} {G F : β × ℂ → ℂ} {k : ℕ}

structure ActiveRow (i : Fin (n+1)) (δ : ℝ) (G : β × ℂ → ℂ) : Prop where
  pole : T.PoleRegular i 0 (T.active i δ) G
  outer : i = Fin.last n → T.Growth i 0 (T.active i δ) G

def NearRow (i : Fin (n+1)) (G : β × ℂ → ℂ) := ∀ᶠ δ in 𝓝[>] (0:ℝ), T.ActiveRow i δ G

variable {T}
lemma RowRegular.near (h : T.RowRegular i G) : T.NearRow i G := by
  filter_upwards [TestPath.small_parameters one_pos] with δ hd
  exact ⟨h.pole.restrict (T.active_annulus i 0 hd),fun hi => (h.outer hi).restrict (T.active_annulus i 0 hd)⟩

lemma NearRow.whole (h : T.NearRow (Fin.last n) G) : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) G := by
  obtain ⟨δ,hδ⟩ := h.exists
  rw [← T.active_last δ]
  exact ⟨hδ.pole.smooth,hδ.outer rfl,hδ.pole.costs⟩

lemma NearRow.delay (h : T.NearRow i G) (d : ℕ) : (T.delay d).NearRow i G := by
  filter_upwards [h] with δ h
  have hh := T.delay_le d 0 (T.active i δ)
  refine ⟨⟨h.pole.smooth.filter_mono hh,?_,?_⟩,fun hi => ?_⟩
  · obtain ⟨N,H,hH,K,hK,hg⟩ := h.pole.growth
    exact ⟨N,H,hH,K,hK,hg.filter_mono hh⟩
  · obtain ⟨ε,he,r,hr,hg⟩ := h.pole.costs
    exact ⟨ε,he,r,hr,hg.filter_mono hh⟩
  obtain ⟨H,hH,K,hK,hg⟩ := h.outer hi
  exact ⟨H,hH,K,hK,hg.filter_mono hh⟩

lemma NearRow.zero : T.NearRow i 0 := RowRegular.zero.near
variable [m.NeBot]

lemma Costs.active_mul (hd : δ ∈ Ioc (0:ℝ) 1) (hg : T.Costs i k (T.active i δ) G) (hf : T.PoleGrowth i k (T.active i δ) F) :
    T.Costs i k (T.active i δ) (F*G) := by
  obtain ⟨ε,he,r,hr,hg⟩ := hg
  obtain ⟨N,C,hc,K,hk,hf⟩ := hf
  have hq : 0 < r/4 := by positivity
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hg,hf,T.cost i k _ he hq (add_nonneg hc hk),(T.height_cost i k N he hq).filter_mono (T.active_annulus _ _ hd),
    (T.val_large i k _).eventually_ge_atTop 0] with x hg hf ht hh hv
  rcases hg with hz | ⟨W,hW,hg⟩
  · exact .inl (by simp [hz])
  obtain ⟨_,hz,_,ht⟩ := ht W hW
  have hu := spend_height (norm_nonneg _) (hh W hW) hf
  refine .inr ⟨W,hW,?_⟩
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul hu hg (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,re]
  linarith [mul_nonneg hk hz,mul_nonneg (add_nonneg hc hk) hv]

lemma ActiveRow.add (hg : T.ActiveRow i δ G) (hf : T.ActiveRow i δ F) : T.ActiveRow i δ (G+F) := by
  refine ⟨⟨?_,hg.pole.growth.add hf.pole.growth (T.active_zone i δ 0),(hg.pole.costs.add hf.pole.costs).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.add hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_add (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hg.outer hi).add (hf.outer hi) (((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.active_zone _ _ _))

lemma ActiveRow.mul (hd : δ ∈ Ioc (0:ℝ) 1) (hg : T.ActiveRow i δ G) (hf : T.ActiveRow i δ F) : T.ActiveRow i δ (G*F) := by
  refine ⟨⟨?_,hg.pole.growth.mul hf.pole.growth,
    ((hf.pole.costs.active_mul hd hg.pole.growth).add (hg.pole.costs.active_mul hd hf.pole.growth)).congr ?_⟩,?_⟩
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf using hg.mul hf
  · filter_upwards [hg.pole.smooth,hf.pole.smooth] with x hg hf
    exact (dbar_mul (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)).symm
  exact fun hi => (hf.outer hi).mul (hg.outer hi)

lemma NearRow.add (hg : T.NearRow i G) (hf : T.NearRow i F) : T.NearRow i (G+F) :=
  (hg.and hf).mono fun _ h => h.1.add h.2

lemma NearRow.mul (hg : T.NearRow i G) (hf : T.NearRow i F) : T.NearRow i (G*F) := by
  filter_upwards [TestPath.small_parameters one_pos,hg,hf] with δ hd hg hf
  exact hg.mul hd hf

lemma NearRow.sum {ι : Type*} {s : Finset ι} {g : ι → β × ℂ → ℂ}
    (h : ∀ j ∈ s, T.NearRow i (g j)) : T.NearRow i (∑ j ∈ s,g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end Hilbert16.Flags.Layout.Moving
