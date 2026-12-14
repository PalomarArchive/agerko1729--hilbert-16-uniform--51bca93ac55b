module

public import Hilbert16.Interior.BridgeRules

@[expose] public section

/-! # The box and root endpoints extend to the closed argument sets -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {V : Set X} {H : Set Y} {x : X}

theorem closed_value (hx : x ∈ closure V) {f : X → Y} (hc : Continuous f) (hk : IsClosed H)
    (hm : ∀ z ∈ V, f z ∈ H) : f x ∈ H := closure_minimal hm (hk.preimage hc) hx

theorem closed_bound (hx : x ∈ closure V) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : ∀ z ∈ V, f z ≤ g z) : f x ≤ g x := closure_minimal hm (isClosed_le hf hg) hx

omit [FiniteDimensional ℝ Q] in
theorem closed_corner (hk : IsClosed K) (d : ℝ) : IsClosed (Model.corner (n := n) K d) := by
  have h (i) : Continuous (Model.slots (P := Q) (n := n) i) :=
    continuous_iff_continuousAt.mpr fun _ => (Model.analytic_slots _ _).continuousAt
  exact (hk.preimage continuous_fst.fst).inter ((isClosed_le continuous_fst.snd.fst.norm continuous_const).inter
    ((isClosed_le continuous_const (h 0)).inter ((isClosed_le continuous_const (h 4)).inter
      ((isClosed_le (h 3).abs continuous_const).inter ((isClosed_le (h 1).abs continuous_const).inter
        ((isClosed_le (h 2).abs continuous_const).inter (isClosed_le continuous_snd.abs continuous_const)))))))

abbrev boxAtom {B : Box Q n} (A : B.Kit O K ρ R) (hk : IsClosed K) (b : Bool) : Atom :=
  ⟨space _,space ℝ,(A.domain b).U,(A.domain b).isOpen,endpoint (B.model b).field,fun _ h =>
    analytic_endpoint (A.solves b (closure_minimal (fun _ hx =>
      Model.domain_sub O A.subset A.pos hx.1.1) (closed_corner hk _) h))⟩

abbrev rootAtom {B : Damped Q n} (A : B.Kit O K ρ R) (hk : IsClosed K) (J : Domain Plane) : Atom where
  A := space (Damped.Independent Q n × ℝ)
  B := space ℝ
  box := (A.domain J).U
  openBox := (A.domain J).isOpen
  f := endpoint B.F
  extension := by
    intro w hw
    have he := continuous_iff_continuousAt.mpr fun x => (B.analytic_encode x).continuousAt
    exact analytic_endpoint (B.encoded_valid (A.solves (closed_value hw ((he.comp continuous_fst).prodMk continuous_snd)
      (closed_corner hk _) (fun x hx => Model.domain_sub O A.subset A.pos ((A.mem_domain J x).mp hx).1))))

theorem cone_closed (C : TwoClock.Cone m n) : IsClosed {v | C.closed v} := by
  apply isClosed_of_closure_subset
  intro x hx
  have hc {k : ℕ} (A : TwoClock.Rates k) (i : Fin k) : Continuous (fun x => A.speed x i) :=
    continuous_iff_continuousAt.mpr fun x => (A.analytic_speed x i).continuousAt
  exact ⟨closed_bound hx continuous_const continuous_fst (fun _ h => h.1),
    closed_bound hx (continuous_const.mul continuous_fst) continuous_snd (fun _ h => h.2.1),
    closed_bound hx continuous_snd (continuous_const.mul continuous_fst) (fun _ h => h.2.2.1),
    fun i => closed_bound hx continuous_const (hc _ i) (fun _ h => h.2.2.2.1 i),
    fun i => closed_bound hx (continuous_const.mul continuous_fst) (hc _ i) (fun _ h => h.2.2.2.2 i)⟩

abbrev coneAtom (C : TwoClock.Cone m n) {f : KernelArg (Q × Amplitudes m) n → ℝ} {d : ℝ}
    (G : Envelope f (TwoClock.working K d) ρ R C.envelope) (hk : IsClosed K) (hs : O.U ⊆ K) (hd : 0 < d) : Atom where
  A := space (TwoClock.Input Q m n × ℝ)
  B := space ℝ
  box := (C.domain O d G.cap).U
  openBox := (C.domain O d G.cap).isOpen
  f := endpoint (C.kernel.field f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ (C.domain O d G.cap).U) := C.admits O G hs hd hx
    have ha : TwoClock.At C G w.1 :=
      ⟨closed_value hw continuous_fst.snd.snd (cone_closed C) (fun x hx => (hi x hx).1.cone),
       closed_value hw continuous_fst.fst.fst hk (fun x hx => (hi x hx).1.inside),
       closed_bound hw continuous_fst.fst.snd.norm continuous_const (fun x hx => (hi x hx).1.slow),
       closed_bound hw continuous_fst.snd.fst.norm continuous_const (fun x hx => (hi x hx).1.fast)⟩
    exact (ha.solve (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2))).2.2

end Hilbert16.Interior.Bridge

