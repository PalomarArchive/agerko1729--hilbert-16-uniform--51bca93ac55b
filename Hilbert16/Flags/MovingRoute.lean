module

public import Hilbert16.Flags.MovingChoose
public import Hilbert16.Flags.WideCore

@[expose] public section

/-! Normalize a prescribed leading route. Both lateral limits coincide. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)


variable (R : β → TestPath.Bands Y) (μ : Fin (n+1) → ℝ) (c c' : ℂ)

inductive Route : Fin (n+1) → List ℝ → ℕ → Prop
  | terminal (w : List ℝ) (I : Finset ℝ) (hb : T.Cut W R 0 w (μ 0) I)
      (left : T.Lateral (child R w (μ 0)) 1 c) (right : T.Lateral (child R w (μ 0)) (-1) c') :
      Route 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (hb : T.Cut W R i w (μ i) I) (d)
      (tail : Route (prev i) (w ++ [μ i]) d) : Route i w (3*I.card+1+d)

def products (i : Fin (n+1)) (x : β × ℂ) :=
  ∏ j ∈ Finset.Iic i, weight (W j) (μ j) x

lemma products_zero : products W μ 0 = weight (W 0) (μ 0) := by
  have h : Finset.Iic (0 : Fin (n+1)) = {0} := by ext; simp
  ext x
  simp [products,h]

lemma products_next (hi : i ≠ 0) :
    products W μ i = products W μ (prev i) * weight (W i) (μ i) := by
  have h : Finset.Iic i = insert i (Finset.Iic (prev i)) := by
    ext z
    simp only [Finset.mem_Iic,Finset.mem_insert]
    exact ⟨fun h => h.eq_or_lt.imp_right le_prev,fun h => h.elim Eq.le (fun hz => hz.trans (prev_lt hi).le)⟩
  have hn : i ∉ Finset.Iic (prev i) := by simp [(prev_lt hi).not_ge]
  ext x
  simp only [products,h,Finset.prod_insert hn,Pi.mul_apply]
  rw [mul_comm]



variable {T W R μ c c'} [m.NeBot]

theorem Route.normalized (hl : T.Route W R μ c c' i w d) (h : T.Selections W R) (hW : T.Weights W) (hg : T.Passable R i k w G) :
    c = c' ∧ Tendsto (products W μ i * G) (T.points (k+d) (T.core i 1)) (𝓝 c) := by
  induction hl generalizing k G with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.weight_pass (hg.isolate_weight hb h hW)
    obtain ⟨ε,he,hi,h₁,h₂⟩ := ((TestPath.small_parameters one_pos).and (hi.and (hc.and hc'))).exists
    have hm := (hh.withWeight hW he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [products_zero,← Nat.add_assoc]
    exact ⟨hm.1,hm.2.mono_left (T.cores 0 (s+1) he)⟩
  | step i w I hi hb d ht ih =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    obtain ⟨ε,he,hg'⟩ := hh.advance_weight hW hi hb hb.mem (hg.isolate_weight hb h hW)
    obtain ⟨h₁,h₂⟩ := ih hg'
    have hs : k+(3*I.card+1+d)=s+1+d := by unfold s; omega
    rw [hs,products_next W μ hi,mul_assoc]
    refine ⟨h₁,(h₂.mono_left (T.inner hi _)).congr' ?_⟩
    filter_upwards [T.here _ _] with x hx
    have hB : T.blend i ε x = 1 := ((T.D x.1).blend_unit he ((T.back _ _).trans_le hx.2) hx.1).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]

theorem Route.limit (hl : T.Route W R μ c c' (Fin.last n) [] d) (h : T.Selections W R) (hW : T.Weights W)
    (hv : ∀ᶠ x in m, (R x).admissible []) (hg : T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (raw R []))
    (u : β → ℝ) (hu : ∀ᶠ x in m, T.stage d x ≤ u x) :
    c = c' ∧ Tendsto (fun x => products W μ (Fin.last n) (x,u x) * (R x).band [] (u x)) m (𝓝 c) := by
  have hb : T.Passable R (Fin.last n) 0 [] (raw R []) :=
    ⟨by simp,hv,hg,Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨h₁,h₂⟩ := hl.normalized h hW hb
  rw [zero_add] at h₂
  have ht := T.ray_half d (Fin.last n) 1 ⟨one_pos,le_rfl⟩ u hu
  exact ⟨h₁,h₂.comp (ht.mono_right inf_le_left)⟩


theorem Route.fixed_margin (hl : T.Route W R μ c c' i w d) (h : T.Selections W R) (hW : T.Weights W) (hg : T.Passable R i k w G)
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    Tendsto (products W μ i * G) (T.points (k+d) (T.core i δ)) (𝓝 c) := by
  cases hl with
  | terminal w I hb hc hc' =>
    let s := k+3*I.card
    have hh := hg.later (show k ≤ s by unfold s; omega)
    have hi := hh.weight_pass (hg.isolate_weight hb h hW)
    obtain ⟨ε,hε,hi,h₁,h₂⟩ := ((TestPath.small_parameters hd.1).and (hi.and (hc.and hc'))).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,hε.2.trans hd.2⟩
    have hm := (hh.withWeight hW he (μ 0)).estimate.limit he (T.transfer_edge c he hi 1 h₁)
      (T.transfer_edge c' he hi (-1) h₂)
    rw [products_zero,← Nat.add_assoc]
    exact hm.2.mono_left (cores_le he hd hε.2)
  | step i w I hi hb d ht =>
    obtain ⟨ε,hε,hP⟩ := ((TestPath.small_parameters (half_pos hd.1)).and (hg.follow_weight hi hb h hW)).exists
    have he : ε ∈ Ioc (0:ℝ) 1 := ⟨hε.1,by linarith [hε.2,hd.2]⟩
    have hm := (ht.normalized h hW hP).2
    rw [show k+(3*I.card+1+d) = k+3*I.card+1+d by omega,products_next W μ hi,mul_assoc]
    refine (hm.mono_left ((T.core_sector _ _ hd).trans (sector_in_core hi))).congr' ?_
    filter_upwards [T.here _ _] with x hx
    obtain ⟨hz,hb⟩ := ((T.D x.1).core_iff hd).mp hx.1
    have hB : T.blend i ε x = 1 :=
      ((T.D x.1).blend_one he hz ((T.back _ _).trans_le hx.2) (by linarith [hε.2,hd.1])).eq_of_nhds
    simp only [Pi.mul_apply,T.patch_inner hB]



end Hilbert16.Flags.Layout.Moving
