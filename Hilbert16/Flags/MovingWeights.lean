module

public import Hilbert16.Flags.RayFlat
public import Hilbert16.Transfer.Regular

@[expose] public section

/-! The real phase for the family and every individual ray.
Only finitely many unit-rate estimates are needed before
choosing an exponent on an individual ray. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {Y : Type} [Zero Y] {R : β → TestPath.Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ)


def onRay (x : β) (i : Fin (n+1)) := sectionAt x (W i)

structure Weights : Prop where
  regular : ∀ i t ε, ε ∈ Ioc (0:ℝ) 1 → T.Regular i 0 (T.core i ε) (weight (W i) t)
  fixed : ∀ᶠ x in m,(T.D x).Weights (onRay W x)

def Selections (R : β → TestPath.Bands Y) := ∀ᶠ x in m,(T.D x).Selections (onRay W x) (R x)

structure Cut (R : β → TestPath.Bands Y) (i : Fin (n+1)) (w : List ℝ) (t : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  pick : ∀ k,(T.collars i k).Picks (W i) (raw R w) (child R w) I t
  next : i ≠ 0 → ∀ s ∈ I,(∀ᶠ x in m,(R x).admissible (w ++ [s])) ∧ T.Patchable i (child R w s)
  earlier : i ≠ 0 → ∀ s ∈ I,s < t → ZeroAt (m:=m) R (w ++ [s])
  zero : i = 0 → ∀ s ∈ I,s < t → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[T.points 0 (T.collar i ε)] child R w s

variable {T W}

theorem Passable.ray_flat (hb : T.Passable R i k w G) (h : T.Selections W R) (hw : T.Weights W)
    (hz : ZeroAt (m:=m) R w) : T.Flat i G := by
  filter_upwards [hb.valid,hb.regular.fixed,h,hw.fixed,hz] with x hv hr he hw hz
  let H : (T.D x).Node (R x) := ⟨i,w,hb.length,hv,sectionAt x G,hr,
    hb.agrees.mono fun _ hh => (far_mem _).mono fun z hz => hh x z hz⟩
  exact he.flat hw H hz

omit [Zero Y] in
theorem Passable.weight_pass (hb : T.Passable R i k w G)
    (hi : (T.collars i k).IsolatedAt (W i) (raw R w) (child R w) t) :
    ∀ᶠ ε in 𝓝[>] 0,Decays (T.points k (T.collar i ε)) (T.V i) (weight (W i) t * G-child R w t) := by
  filter_upwards [hi,hb.agrees.moving k] with ε he hG
  obtain ⟨c,hc,X,hX⟩ := he
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,hG] with x hX hG
  rw [Pi.sub_apply,Pi.mul_apply,hG]
  exact hX

omit [Zero Y] in
theorem picked_later (hd : k ≤ d) (h : (T.collars i k).IsolatedAt (W i) G (child R w) t) :
    (T.collars i d).IsolatedAt (W i) G (child R w) t :=
  h.mono fun _ ⟨c,hc,C,he⟩ => ⟨c,hc,C,he.filter_mono (T.later hd)⟩

omit [Zero Y] in
theorem Passable.withWeight [m.NeBot] (hb : T.Passable R i k w G)
    (hw : T.Weights W) (he : ε ∈ Ioc (0:ℝ) 1) (t) :
    T.Regular i k (T.core i ε) (weight (W i) t * G) :=
  ((hw.regular _ _ _ he).restrict (T.later (Nat.zero_le _))).mul (hb.regular.restrict (T.core_zone _ _ he))


end Hilbert16.Flags.Layout.Moving
