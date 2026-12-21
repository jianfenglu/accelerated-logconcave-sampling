import ColdStartV13.V0806FixedFourth
import ColdStartV13.V0806InitialPricedChart
import ColdStartV13.V0806ChronologicalMask
import ColdStartV13.VisitPostChartGatedAssembly
import ColdStartV13.VisitTerminalSharpAll

namespace ColdStartV13.V0806FixedFourthRoutes
open Set NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTriangularTrace
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill peek)
open ColdStartV13.VisitNativeTraceReinsertion (chart)
open ColdStartV13.VisitTerminalAllNodeTape (B N source)
open ColdStartV13.VisitTerminalFullArrayPack (native pack fill right_inv)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitFreshRootHigher (Price)
open ColdStartV13.VisitTerminalSharpShear (cap)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.Quadrature (node)
open V0806ChronologicalMask (Spec)
open V0806FixedFourth (ChartPrice)
open scoped ContDiff NNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

private theorem native_price (D : Data d) (_H : D.H=h+1)
    (E : B D.p h d≃B D.p h d) (hC : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hL : Price E 8 (cap D.A D.k D.k16)) (hInv : LipschitzWith 8 E.symm) :
    ChartPrice D (native E) := by
  obtain ⟨hC',hI',_,_,_⟩ := VisitTerminalFullArrayPack.actual E hC hI
  obtain ⟨hF,hInv'⟩ := VisitTerminalAmbientPrice.ambient E hL hInv
  let n := M D.p h
  let l := 1+9*((n:ℝ)+1)
  let J := ((n:ℝ)+1)*(cap D.A D.k D.k16:ℝ)
  have hA : 90≤D.A := by have := D.hA; omega
  have hh : h=D.H-1 := by omega
  have hGeom := VisitPostChartGeometricCost.physical hA D.k16 rfl D.cut
  have hR : 1≤(2:ℝ)^D.L := one_le_pow₀ (by norm_num)
  have hUp : ((2:ℝ)^D.L)^20≤((2:ℝ)^D.L)^27 :=
    pow_le_pow_right₀ hR (by norm_num)
  have hl : 0≤l := by dsimp only [l]; positivity
  have hJ : 0≤J := by dsimp only [J]; positivity
  have hl₂ : l≤((2:ℝ)^D.L)^20 := by subst h; exact hGeom.1
  have hJ₂ : J≤((2:ℝ)^D.L)^20 := by
    subst h
    change ((VisitTerminalFullArrayPack.M (D.s*D.A) (D.k/2-1):ℝ)+1)*(cap D.A D.k D.k16:ℝ)≤
      ((2:ℝ)^Precision.bits D.A D.k D.s)^20
    simpa only [cap,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using hGeom.2
  refine ⟨hC',hI',l,J,hl,hl₂.trans hUp,hJ,hJ₂.trans hUp,?_,?_⟩
  · intro x
    exact (hI'.differentiable (by norm_num) (native E x)).hasFDerivAt.le_of_lipschitz hInv'
  · intro x
    exact ((hC'.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hF.dlip

/-- Numeric inverse/Hessian price on the specified continuous initial chart,
pinned by literal momentum, also at t=0. -/
theorem initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : S C≃S C)
    (he : ∀ y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) :
    ChartPrice C E := by
  let k := slot (p:=C.p) (h:=h) none
  let r : Slots (M C.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨e,he₀,he₁,_,_,_,_,_,hRead,_,hPhys,_⟩ := V0806InitialAmbientJets.actual (h:=h) C k ht
  have eq : chart r hr e=E := Equiv.ext (fun y=>(hPhys y).trans (he y).symm)
  rw [←eq]
  obtain ⟨hC,hI⟩ := VisitTraceExtension.parallelChart_jets r.pack r.fill (pack_fill r hr) e he₀ he₁
  obtain ⟨hInv,hJet⟩ := V0806InitialPricedChart.numeric C k ht e he₀ hRead
  have hR : 2≤(2:ℝ)^C.L := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) C.pars.2.2)
  have hPow : (2:ℝ)^27≤((2:ℝ)^C.L)^27 :=
    pow_le_pow_left₀ (by norm_num) hR 27
  exact ⟨hC,hI,2,3/2,by norm_num, (by norm_num : (2:ℝ)≤2^27).trans hPow,
    by norm_num, (by norm_num : (3/2:ℝ)≤2^27).trans hPow,
    fun _=>norm_fderiv_le_of_lipschitz ℝ hInv,hJet⟩

/-- Numeric price on the original signed chronological chart, identified
pointwise with the genuinely priced masked chart before using any law. -/
theorem signed (C : Data d) (_H : C.H=h+1) (i j : Clock C.p)
    (hi : i∈rootIndices C.p) (l : List (Clock C.p)) (hl : l.length+1≤h) (u : UBox) :
    let w := rayAt i l (Nat.le_of_succ_le hl)
    let r := fullSlots i hi (j::l) hl
    let hr := rows_nodup i hi (j::l) hl
    ∀e : Tape X (l.length+1)≃Tape X (l.length+1),
      (∀ a b (z : Input C.p (h+1) d),
        e (rawTrace a b i z l,actualW w z,actualG a b w z)=
          (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w u z)) →
      ChartPrice C (chart r hr e) := by
  intro w r hr e he
  let v := node ((2^C.p)^2) i
  have hv := node_mem_unitInterval ((2^C.p)^2) i
  have hA : 90≤C.A := by have := C.hA; omega
  have hH : C.H≤C.k := Nat.div_le_self _ _
  obtain ⟨σ,hσ⟩ := V0806ChronologicalMask.prefix_mask C.frame C.p1 i hi l (Nat.le_of_succ_le hl)
  let mask := Function.update σ (atNode i hi l (by omega)) (some u)
  let f := fun a b (z : Input C.p (h+1) d)=>
    (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w u z)
  have hm : Spec C.frame C.p1 i hi (j::l) hl f mask := V0806ChronologicalMask.append j l hl hσ u
  obtain ⟨E,hE,hI,hL,hInv,hread⟩ := VisitPostChartGatedHead.actual hA C.k16 rfl C.cut C.hk C.hsc
    C.hU C.hlip C.x₀ C.hmode h (by omega) v hv mask
  have htape (a b : ℝ) (z : Input C.p (h+1) d) : e (rawTrace a b i z (j::l))=f a b z := by
    exact (congrArg e (V0806RawTraceRealization.input_pair i j l hl a b z)).trans (he a b z)
  have hEq : chart r hr e=native E := V0806ChronologicalMask.identify C.frame C.p1 i hi (j::l) hl f mask hm e htape E
    (fun a b z=>⟨Prod.ext (hread a b z).1 (hread a b z).2.1,(hread a b z).2.2.2⟩)
  rw [hEq]
  exact native_price C _H E hE hI hL hInv

/-- Literal packed identification of a whole-tree native chart by
its true root, shear, and all labelled rows. The native extension
specifies every complementary coordinate, so this is literal equality. -/
theorem fullTreeLiteral (D : Data d) (E : S D≃S D)
    (hNative : ∃ e : B D.p h d≃B D.p h d, E=native e)
    (hRows : ∀ a b x, let z := draw a b (pack D.p h d x)
      (E x).1=rootReadout D.frame a b 1 z ∧
      (E x).1=x.1+(1/2:ℝ) • peek (slot none) (E x) ∧
      ∀ w : N D.p h, (peek (slot (some (.inl w))) (E x),peek (slot (some (.inr w))) (E x))=
        actualLocalReadout D.frame a b w.val zeroGain z)
    (J : B D.p h d≃B D.p h d)
    (hRead : ∀ a b (z : Input D.p (h+1) d), let y := J (source a b z)
      y.1.1=rootReadout D.frame a b 1 z ∧
      y.1.1=z.1.1+(1/2:ℝ) • y.1.2 ∧
      ∀w : N D.p h, y.2 w=actualLocalReadout D.frame a b w.val zeroGain z) :
    E=native J := by
  obtain ⟨e,rfl⟩ := hNative
  have eq : e=J := by
    ext1 v
    let x := fill D.p h d v
    let z := draw 0 0 v
    have hx : pack D.p h d x=v :=
      DFunLike.congr_fun (right_inv D.p h d) v
    have hz : source 0 0 z=v := realized 0 0 v
    have hpack : pack D.p h d (native e x)=e v :=
      (VisitTraceExtension.read_replace (pack D.p h d) (fill D.p h d) (right_inv D.p h d) e x).trans (congrArg e hx)
    have he₁ : (e v).1.1=(native e x).1 :=
      (congrArg (fun q : B D.p h d=>q.1.1) hpack).symm
    have he₂ : (e v).1.2=peek (slot none) (native e x) :=
      (congrArg (fun q : B D.p h d=>q.1.2) hpack).symm
    have here := hRows 0 0 x
    dsimp only at here
    rw [hx] at here
    have there := hRead 0 0 z
    dsimp only at there
    rw [hz] at there
    have h₀ : (e v).1.1=(J v).1.1 := he₁.trans (here.1.trans there.1.symm)
    have hxz : x.1=z.1.1 :=
      (congrArg (fun q : B D.p h d=>q.1.1) hx).trans
        ((congrArg (fun q : B D.p h d=>q.1.1) hz).symm)
    have h₁ : (e v).1.1=z.1.1+(1/2:ℝ) • (e v).1.2 := by
      calc
        _ = x.1+(1/2:ℝ) • peek (slot none) (native e x) := he₁.trans here.2.1
        _ = _ := by rw [hxz,he₂]
    have hm : (1/2:ℝ) • (e v).1.2=(1/2:ℝ) • (J v).1.2 :=
      add_left_cancel ((h₁.symm.trans h₀).trans there.2.1)
    have hmv : (e v).1.2=(J v).1.2 := by
      have hh := congrArg (fun q : X=>(2:ℝ) • q) hm
      simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hh
    refine Prod.ext (Prod.ext h₀ hmv) (funext fun w=>?_ )
    have hw : (e v).2 w=(peek (slot (some (.inl w))) (native e x),peek (slot (some (.inr w))) (native e x)) :=
      (congrArg (fun q : B D.p h d=>q.2 w) hpack).symm
    exact hw.trans ((here.2.2 w).trans (there.2.2 w).symm)
  exact congrArg native eq

/-- Numeric price on the selected full post-shear chart. Equality is proved
on all packed inputs using the literal root and labelled-row outputs;
native extension then gives equality on the entire physical array. -/
theorem fullTree (D : Data d) (_H : D.H=h+1) (E : S D≃S D)
    (hNative : ∃ e : B D.p h d≃B D.p h d, E=native e)
    (hRows : ∀ a b x, let z := draw a b (pack D.p h d x)
      (E x).1=rootReadout D.frame a b 1 z ∧
      (E x).1=x.1+(1/2:ℝ) • peek (slot none) (E x) ∧
      ∀ w : N D.p h, (peek (slot (some (.inl w))) (E x),peek (slot (some (.inr w))) (E x))=
        actualLocalReadout D.frame a b w.val zeroGain z) :
    ChartPrice D E := by
  have hA : 90≤D.A := by have := D.hA; omega
  have hH : D.H≤D.k := Nat.div_le_self _ _
  obtain ⟨J,hJ,hI,hL,hInv,hRead⟩ := VisitTerminalSharpShear.actual hA D.k16 rfl D.cut D.hk D.hsc
    D.hU D.hlip D.x₀ D.hmode h (by omega)
  have eq : E=native J := fullTreeLiteral D E hNative hRows J
    (fun a b z=>⟨(hRead a b z).1,(hRead a b z).2.2.1,(hRead a b z).2.2.2⟩)
  rw [eq]
  exact native_price D _H J hJ hI hL hInv

#print axioms initial
#print axioms signed
#print axioms fullTreeLiteral
#print axioms fullTree
end
end ColdStartV13.V0806FixedFourthRoutes

#assert_standard_axioms ColdStartV13.V0806FixedFourthRoutes.initial
#assert_standard_axioms ColdStartV13.V0806FixedFourthRoutes.signed
#assert_standard_axioms ColdStartV13.V0806FixedFourthRoutes.fullTreeLiteral
#assert_standard_axioms ColdStartV13.V0806FixedFourthRoutes.fullTree
