module

public import Hilbert16.Interior.BridgeActionCorners

@[expose] public section

/-!
# Local transfers sufficient for the finite atlas

Each requested germ may have its own parameter domain, amplitudes
and state margin. For additive actions the lower threshold may
increase and the detuning width may decrease. Damped simple-root transfers are required only for constant gains.
For a varying exponential gain with finite limit the ordinary box
rules suffice by the integrated gain identity.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}

def rootBand (weighted : Bool) (N : ℝ) : Domain Plane :=
  if weighted then Domain.whole.restrict (fun w => N-w.2) (fun _ _ => analyticAt_const.sub analyticAt_snd)
  else Domain.whole

theorem band_margin (b : Bool) (N : ℝ) : Margins (rootBand b N) := by
  cases b
  · exact Margins.whole
  simp only [rootBand,↓reduceIte]
  exact Margins.whole.restrict ((Code.const N).sub Code.second)

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
theorem mem_band (B : Damped Q n) (N : ℝ) (p : Box.Params Q n) (s t : ℝ)
    (hs : B.weighted → B.toBox.gain p s < N) (ht : B.weighted → B.toBox.gain p t < N) :
    (B.coeff (p,s,t)).2.2 ∈ (rootBand B.weighted N).U := by
  unfold rootBand
  split
  next h =>
    refine ⟨mem_univ _,?_⟩
    change 0 < N-(B.coeff (p,s,t)).2.2.2
    rw [sub_pos]
    simp only [Damped.coeff,h,↓reduceIte,Box.amount,peak]
    split
    · exact hs h
    exact ht h
  exact mem_univ _

def pure (C : TwoClock.Cone m n) := ∀ i, C.slow.α i = 0 ∧ 0 < C.slow.β i

def rational (x : ℝ) := ∃ q : ℚ, x = q
def listed (E : Profile n) := ∀ i, rational (E.r i)
def ordinary (B : Box Q n) := listed B.layers ∧ rational B.lam
def lattice (C : TwoClock.Cone m n) := ∃ s : ℝ, 0 < s ∧
  (∀ i, rational (C.slow.β i/s)) ∧ ∀ i, rational (C.fast.α i) ∧ rational (C.fast.β i/s)

structure Supply (T : Set Atom) : Prop where
  box : ∀ (Q : FiniteSpace) {n} (B : Box Q.X n) {p : Q.X}, ordinary B → AnalyticAt ℝ B.f (p,0,0) →
    ∃ O K ρ, ∃ A : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧ boxAtoms T A
  root : ∀ (Q : FiniteSpace) {n} (B : Damped Q.X n) {p : Q.X}, B.weighted = false → ordinary B.toBox → AnalyticAt ℝ B.f (p,0,0) →
    AnalyticAt ℝ B.unit (p,0) → 0 < B.unit (p,0) →
    ∃ O K ρ, ∃ A : B.Kit O K ρ ρ, p ∈ O.U ∧ Margins O ∧
      Code T (A.domain Domain.whole).U (endpoint B.F)
  large : ∀ (Q : FiniteSpace) {n} (B : Box Q.X n) (up : Bool) {p : Q.X}, listed B.layers → AnalyticAt ℝ B.f (p,0,0) →
    ∃ O K ρ, ∃ A : Additive.Kit B O K ρ ρ, p ∈ O.U ∧ Margins O ∧
      Code T A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f))
  two : ∀ (Q : FiniteSpace) {m n} (C : TwoClock.Cone m n) {p : Q.X}
    {f : KernelArg (Q.X × Amplitudes m) n → ℝ}, pure C → lattice C → AnalyticAt ℝ f ((p,0),0,0) →
    ∃ O : Domain Q.X, ∃ K d ρ, ∃ G : Envelope f (TwoClock.working K d) ρ ρ C.envelope,
      p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ 0 < d ∧ Code T (C.domain O d G.cap).U (endpoint (C.kernel.field f))
  annulus : ∀ (Q : FiniteSpace) {m n} (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {p : Q.X} {f : KernelArg (Q.X × Amplitudes m) n → ℝ}, listed S → listed E →
    (∀ i, rational (β i)) → AnalyticAt ℝ f ((p,0),0,0) →
    ∃ O : Domain Q.X, ∃ K d ρ, ∃ G : Additive.Annulus.Kit f K d ρ ρ S E β, ∃ δ,
      p ∈ O.U ∧ Margins O ∧ O.U ⊆ K ∧ 0 < δ ∧ δ < 1/2 ∧
      Code T (G.dom O δ).U (endpoint ((Additive.Annulus.kernel S E β).field f))

inductive TransferAtom : Atom → Prop
  | box (Q : FiniteSpace) {n} {B : Box Q.X n} {O K ρ}
      (A : B.Kit O K ρ ρ) (hk : IsCompact K) (b : Bool) (hg : ordinary B) : TransferAtom (boxAtom A hk.isClosed b)
  | root (Q : FiniteSpace) {n} {B : Damped Q.X n} {O K ρ}
      (A : B.Kit O K ρ ρ) (hk : IsCompact K) (hw : B.weighted = false) (hg : ordinary B.toBox) :
      TransferAtom (rootAtom A hk.isClosed Domain.whole)
  | large (Q : FiniteSpace) {n} {B : Box Q.X n} {O K ρ}
      (A : Additive.Kit B O K ρ ρ) (hk : IsCompact K) (hq : 0 < A.low) (hs : A.width < 1/2) (up : Bool)
      (hg : listed B.layers) : TransferAtom (largeAtom A hk.isClosed hq hs up)
  | two (Q : FiniteSpace) {m n} (C : TwoClock.Cone m n) (hp : pure C) (hg : lattice C)
      {f : KernelArg (Q.X × Amplitudes m) n → ℝ} {O : Domain Q.X} {K d ρ}
      (G : Envelope f (TwoClock.working K d) ρ ρ C.envelope) (hk : IsCompact K) (hs : O.U ⊆ K) (hd : 0 < d) :
      TransferAtom (coneAtom C G hk.isClosed hs hd)
  | annulus (Q : FiniteSpace) {m n} {S : Profile m} {E : Profile n} {β : Amplitudes n}
      {f : KernelArg (Q.X × Amplitudes m) n → ℝ} {O : Domain Q.X} {K d ρ δ}
      (G : Additive.Annulus.Kit f K d ρ ρ S E β) (hk : IsCompact K) (ho : O.U ⊆ K) (hd : 0 < δ) (hs : δ < 1/2)
      (hg : listed S) (hf : listed E) (hb : ∀ i, rational (β i)) : TransferAtom (annulusAtom G hk.isClosed ho hd hs)

def transfers : Set Atom := {a | TransferAtom a}

end Hilbert16.Interior.Bridge
