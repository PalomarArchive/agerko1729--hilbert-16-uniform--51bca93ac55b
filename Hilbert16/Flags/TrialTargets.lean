module

public import Hilbert16.Flags.TrialField

@[expose] public section

/-! Variations of the target within its Taylor error
preserve all real scale rates. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {y : ι → ℝ} {C R : ℝ} {r : β → ℝ}

def sweep (Q : β → Gaussian.Request ι d) (v : ι → ℂ) (p : β × ℂ) : Request ι d :=
  {Q p.1 with target := (Q p.1).target + p.2 • v}

theorem Receding.sweep {Q : β → Gaussian.Request ι d} (h : Receding Q y C m) (v : ι → ℂ)
    (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3)) :
    Receding (sweep Q v) y (C+R*‖v‖) (discs m r) := by
  refine ⟨h.value.comp discs.base,h.jets.comp discs.base,h.height.comp discs.base,discs.every.mpr ?_⟩
  filter_upwards [h.accurate,hr] with x hx hr t ht
  change ‖(Q x).target+t • v-(Q x).taylor‖ ≤ (C+R*‖v‖)*|(Q x).place.im|^(d+3)
  rw [add_sub_right_comm,add_mul,mul_right_comm R]
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (ht.trans hr) (norm_nonneg _)

end Hilbert16.Flags.Gaussian.Request

namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (P : L.TargetFamily m B (Y := Y)) (bg : Fin (n+1) → Y → ℂ) (v : Y) (r : β → ℝ)

def sweep : L.TargetFamily (discs m r) B (Y := Y) where
  anchor := P.anchor ∘ Prod.fst
  far := P.far.comp discs.base
  place := P.place ∘ Prod.fst
  lower := discs.base.eventually P.lower
  background p i z := if z.im = 0 then P.background p.1 i z else bg i (P.ord p.1 + p.2 • v)
  ord p := P.ord p.1 + p.2 • v

lemma sweep_real (p : β × ℂ) (i : Fin (n+1)) (t : ℝ) :
    (P.sweep bg v r).background p i t = P.background p.1 i t := by simp [sweep]

lemma sweep_rate (p : β × ℂ) (i : Fin (n+1)) :
    L.rate (P.anchor p.1) ((P.sweep bg v r).background p) i = L.rate (P.anchor p.1) (P.background p.1) i := by
  have he : L.realPath (P.anchor p.1) ((P.sweep bg v r).background p) i = L.realPath (P.anchor p.1) (P.background p.1) i :=
    funext fun t => congrArg Complex.re (L.path_eq_at (fun j _ => P.sweep_real bg v r p j t) i)
  unfold Layout.rate
  rw [he]

variable {P bg}
lemma Reaches.sweep {x : β} {t : ℂ} {y u : Y} (h : P.Reaches bg x y u)
    (hz : (P.place x).im = 0 → t = 0) : (P.sweep bg v r).Reaches bg (x,t) y u := by
  refine ⟨?_,fun i hi => (h.center i hi).trans (P.sweep_real bg v r (x,t) i _).symm,?_⟩
  · intro i hi
    change bg i (P.ord x+t • v) = if (P.place x).im = 0 then P.background x i (P.place x) else _
    split
    · rename_i he
      rw [hz he,zero_smul,add_zero]
      exact h.target _ hi
    rfl
  intro i hi
  rw [funext (P.sweep_real bg v r (x,t) i)]
  exact h.speed _ hi

variable {ι : Type} [Fintype ι] {d : ℕ} {R : ℝ}
  {g : Fin (n+1) → (ι → ℂ) → ℂ} {S : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d} (w : ι → ℂ) {r} (h : S.TargetJets g Q)
  (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
include h hr

theorem TargetJets.sweep : (S.sweep g w r).TargetJets g (Gaussian.Request.sweep Q w) := by
  refine ⟨h.pos,discs.base.eventually h.place,?_,discs.every.mpr ?_⟩
  · filter_upwards [discs.base.eventually h.target] with p hp
    exact congrArg (fun t => t+p.2 • w) hp
  filter_upwards [h.reach,h.place,hr] with x hx hp hr t ht
  refine hx.sweep w r fun hz => ?_
  rw [hp,hz,abs_zero,zero_pow (by omega),mul_zero] at hr
  exact norm_le_zero_iff.mp (ht.trans hr)

theorem TargetJets.sweep_point : (S.sweep g w r).point =ᶠ[discs m r] L.trialSweep g w S.point := by
  filter_upwards [(h.sweep w hr).reach,discs.base.eventually h.reach] with p hx hp
  rw [hx.point,trialSweep,hp.point,L.joint_trial]
  rfl

end Hilbert16.Flags.Layout.TargetFamily


