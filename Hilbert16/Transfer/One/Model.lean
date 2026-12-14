module

public import Hilbert16.Transfer.Tree.Assemble
public import Hilbert16.Transfer.Tree.Holo
public import Hilbert16.Transfer.One.Read

@[expose] public section

/-! The analytic and optimal-truncation data for one
affine-rate transfer. The hypothesis on the endpoint is
stated in the original complex variables. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}

structure Model (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) where
  r : Fin (n+1)
  c : Fin (n+1) → ℝ
  γ : ℝ
  ρ : ℝ
  pos : 0 < γ
  rate : 0 < ρ
  dep : L.dep r
  support : ∀ j < r, c j ≠ 0 → L.dep j
  a : Y → ℂ
  endpt : ℂ × Y → ℂ
  g : One.Columns Y
  E : ℕ → One.Cutoff ρ
  background : ∀ j, AnalyticOnNhd ℂ (bg j) J
  affine : AnalyticOnNhd ℂ a J
  analytic : ∀ v u, u ≤ v → ∀ m, AnalyticOnNhd ℂ (g v u m) J
  bound : ∀ v u, u ≤ v → ∀ m y, y ∈ J → ‖g v u m y‖ ≤ Gevrey.major (E v).C (E v).K m
  endpoint : ∀ {X : Type} {l : Filter X} (u : X → Y) (Q : X → ℂ), One.Domain l Q →
    (∃ K ⊆ J, IsCompact K ∧ ∀ᶠ x in l, u x ∈ K) →
    (∃ C : ℝ, ∀ᶠ x in l, AnalyticAt ℂ endpt (Q x,u x) ∧ ‖endpt (Q x,u x)‖ ≤ C) ∧
    One.Approximates l γ Q (fun v i k x => g v i k (u x)) (fun x => endpt (Q x,u x))

namespace Model
variable (P : L.Model bg J)

def Safe (A : ℝ) := 0 < A ∧ L.GapBuffer A ∧ (∑ j ∈ Finset.Iio P.r, |P.c j|)/A < P.ρ ∧
  ∀ j, Buffers A (extend (L.child P.r).isLt (exponent (L.child P.r) (L.relative P.r P.c j)))

lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  have h := eventually_all.mpr fun j =>
    eventually_buffers (extend (L.child P.r).isLt (exponent (L.child P.r) (L.relative P.r P.c j)))
  filter_upwards [h,L.gapBuffer,eventually_gt_atTop 0,
    eventually_gt_atTop ((∑ j ∈ Finset.Iio P.r,|P.c j|)/P.ρ)] with A h hg hA hb
  refine ⟨hA,hg,?_,h⟩
  rw [div_lt_iff₀ P.rate] at hb
  rwa [div_lt_iff₀ hA,mul_comm]

def charge (S : Finset (Fin (n+1))) (x : Point n Y) : ℂ :=
  (∑ j ∈ S, (P.c j:ℂ) * x.1 j) + P.a x.2

def action (x : Point n Y) := P.ρ*x.1 P.r + P.charge (Finset.Iio P.r) x
def value (x : Point n Y) := P.endpt (P.action x,x.2)

def columns {X : Type*} (ord : X → Y) : One.Columns X := fun v u k x => P.g v u k (ord x)

def row (i : Fin (n+1)) (v : ℕ) : Point n Y → ℂ :=
  One.child P.γ (P.charge (Finset.Iic i)) P.action
    (One.smooth P.E (fun x => ‖x.1 P.r‖) P.action (P.columns Prod.snd)) v

variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) (ord : β × ℂ → Y)

lemma action_read : T.eval ord P.action = T.action P.c P.r P.ρ (P.a ∘ ord) := rfl

lemma row_read (i v) : T.eval ord (P.row i v) = T.bandRow P.c P.r i P.γ (P.a ∘ ord) P.E (P.columns ord) v := by
  funext x
  simp only [Moving.eval,row,Moving.bandRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,
    One.smooth,One.Cutoff.smooth,T.modulus_eq]
  rfl

variable {T ord}

lemma ordinary (h : T.Inputs bg J K ord) :
    ∃ C, T.Ordinary (P.a ∘ ord) (P.columns ord) P.E C (T.zone 0) 0 := by
  have ht := P.affine.continuousOn.mono h.subset
  obtain ⟨C,hC⟩ := (h.band.compact.image_of_continuousOn ht.norm).bddAbove
  have hs := h.band.mem.mono fun _ hx => h.subset hx
  refine ⟨C,h.band.mem.mono (fun _ hx => hC (mem_image_of_mem _ hx)),?_,?_,?_⟩
  · filter_upwards [hs,h.band.hol] with x h ho
    exact (P.affine _ h).comp_of_eq ho rfl
  · exact fun v u hu => hs.mono fun _ h j => P.bound v u hu j _ h
  intro v u hu
  filter_upwards [hs,h.band.hol] with x h ho j
  exact (P.analytic v u hu j _ h).comp_of_eq ho rfl

variable [m.NeBot]

theorem passage (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    ∃ M C C', T.OnePassage P.c P.r P.γ (P.a ∘ ord) P.E (P.columns ord) (T.eval ord P.value) M C ∧
      ∀ᶠ x in T.points 0 (T.zone P.r), AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord P.value)) x.2 ∧
        ‖T.eval ord P.value x‖ ≤ C' := by
  obtain ⟨C,hC⟩ := P.ordinary h
  obtain ⟨M,hM⟩ := h.control
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have ho := h.band.higher (Fin.zero_le P.r)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  obtain ⟨⟨D,hd⟩,he⟩ := P.endpoint ord _ hq ⟨K,h.subset,ho.compact,ho.mem⟩
  refine ⟨M,C,D,⟨P.pos,P.rate,⟨hs.1,hs.2.1,hM,P.dep,P.support,le_rfl,L.child_lt P.dep⟩,
    hC.restrict (T.zone_le (Fin.zero_le _) 0),he⟩,?_⟩
  have hz := (T.Z_hol (i := P.r) le_rfl 0).filter_mono (T.sectors 0 _)
  have hl := (T.layer_hol P.c (Finset.Iio P.r) (fun _ h _ => (Finset.mem_Iio.mp h).le) 0).filter_mono
    (T.sectors 0 _)
  filter_upwards [hd,hb.hol,ho.hol,hz,hl] with x h ha ho hz hl
  have hu : AnalyticAt ℂ (Moving.sectionAt x.1 (T.action P.c P.r P.ρ (P.a ∘ ord))) x.2 :=
    (analyticAt_const.mul hz).add (hl.add ha)
  exact ⟨h.1.comp_of_eq (hu.prod ho) rfl,h.2⟩

end Model
end Hilbert16.Flags.Layout

