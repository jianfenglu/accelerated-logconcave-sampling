import ColdStartV13.V13SignedAngularQualifierBundle
import ColdStartV13.V13SignedAngularDivGradeBundle
import ColdStartV13.V13SignedAngularExactTape
import ColdStartV13.V13SignedAngularTreePrice
import ColdStartV13.V13SignedAngularTerminalPrice
import ColdStartV13.VisitGaussianOutputPrice
import ColdStartV13.VisitGaussianCarriedOperator
import ColdStartV13.V13SignedAngularProductBundle
import ColdStartV13.V13SignedAngularShapePrefixBundle

section
-- Module fragment physical_expression_grade
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.ClockMatrixInverse
open ColdStartV13.SignedAngularExactTape ColdStartV13.SignedAngularDerivativeTree
open ColdStartV13.SignedAngularTreePrice ColdStartV13.SignedAngularUniformMat
open ColdStartV13.SignedAngularTwoLegGrade ColdStartV13.SignedAngularGradePrefix
open ColdStartV13.SignedAngularPhysicalGradRead ColdStartV13.SignedAngularGradePad
open ColdStartV13.SignedAngularGradeProduct ColdStartV13.SignedAngularLeafGrade
open ColdStartV13.SignedAngularGradeLinear ColdStartV13.SignedAngularMatrixBanks
open ColdStartV13.SignedAngularFiberJets ColdStartV13.ImplicitRowVolterra
namespace ColdStartV13.SignedAngularPhysicalExpressionGrade
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "K"=>Option Bool×ι
local notation "M"=>Mat K
variable {R D:Type} [Ring R]

/-- Exact readout of the actual two-leg smooth Banach tape. The last field
is qualitative continuity of the coefficient derivatives and follows
from reading a smooth continuous-path-valued field; no bank estimate
is stored here. -/
structure Readout (r ρ:ℝ) (I G H:R→+R) where
  view:R→LegField K
  product:∀U V b u,view (U*V) b u=matProduct (view U b u) (view V b u)
  integral:∀U b u,view (I U) b u=primitive r (view U) b u
  div:∀U b u,view (G U) b u=actualGradDiv ρ (view U b u)
  adjDiv:∀U b u,view (H U) b u=tr (actualGradDiv ρ (tr (view U b u)))
  fiber:∀U b i j n,FiberCN n (fun t=>clipped (view U) b t i j)

structure Vertex {r ρ:ℝ} {I G H:R→+R} (W:Readout (ι:=ι) r ρ I G H)
    (Λ:ℝ) (L:ℕ) (x:E) (U:R) (m:ℕ) (C:ℝ):Prop where
  qual:∀b,UMat (clipped (W.view U) b)
  grade:∀b u,Grade ρ Λ L m C (W.view U b u) x

theorem uniform_primitive (r:ℝ) (A:LegField K)
    (hF:∀b i j n,FiberCN n (fun t=>clipped A b t i j))
    (hQ:∀b,UMat (clipped A b)) (b:Bool):
    UMat (clipped (primitive r A) b):=by
  let e:=projIcc (0:ℝ) 1 zero_le_one
  have hU(b:Bool):UMat (fun t:ℝ=>integrateMatrix 0 (e t) (clipped A b)):=
    (hQ b).integrate (hF b) (fun _=>0) (fun t=>e t)
      (fun t=>(e t).2.1) (fun t=>by simpa only [sub_zero] using (e t).2.2)
  have hG:UMat (fun _:ℝ=>integrateMatrix 0 1 (clipped A false)):=
    (hQ false).integrate (hF false) (fun _=>0) (fun _=>1) (fun _=>zero_le_one) (fun _=>by norm_num)
  cases b
  · exact (hU false).scale (r/2)
  · exact (hG.plus (hU true)).scale (r/2)

theorem positive_price (a:D→ℝ) (pc ic dc:ℝ) (ha:∀j,0<a j) (hp:0<pc) (hi:0 < ic) (hd:0<dc)
    (t:SignedAngularDerivativeTree.Tree D):0<price a pc ic dc t:=by
  induction t with
  | atom v=>exact ha v
  | product A B hA hB=>exact mul_pos (mul_pos hp hA) hB
  | integrate A hA=>exact mul_pos hi hA
  | gradDiv A hA=>exact mul_pos hd hA

/-- Induction on true evaluable expressions. Qualitative polynomial
growth is propagated in parallel with the manuscript's quantitative
all-cuts grade, and is used only to justify its integration and adjoint. -/
theorem physical_expression {ρ Λ r:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hr:0≤r) (hr1:r≤1)
    (L:ℕ) (hL:0<L) (hLΛ:((2*L:ℕ):ℝ)≤Λ) (x:E) (a:D→R) (base:D→ℝ) (hbase:∀j,0<base j)
    (I G H:R→+R) (W:Readout (ι:=ι) r ρ I G H)
    (HAtoms:∀b,Vertex W Λ L x (a b) 0 (base b)) (t:Expr D):
    Vertex W Λ L x (eval a I G H t) (divergenceCount (erase t))
      (price base (((2*L:ℕ):ℝ)+1) 2 (22*(L:ℝ)*Λ^2) (erase t)):=by
  let p:ℝ:=((2*L:ℕ):ℝ)+1
  let d:ℝ:=22*(L:ℝ)*Λ^2
  let c:Expr D→ℝ:=fun t=>price base p 2 d (erase t)
  let u:=eval a I G H
  have hΛp:0<Λ:=zero_lt_one.trans_le hΛ
  have hpos(T:Expr D):0<c T:=
    positive_price base p 2 d hbase (by dsimp [p];positivity) (by norm_num)
      (by dsimp [d];positivity) (erase T)
  induction t with
  | atom b=>exact HAtoms b
  | product A B ha hb=>
    refine ⟨fun b=>?_,fun b t=>?_⟩
    · have he:(clipped (W.view (u (.product A B))) b)=
        (fun t=>matProduct (clipped (W.view (u A)) b t) (clipped (W.view (u B)) b t)):=by
        funext t
        exact W.product _ _ _ _
      rw [he]
      exact (ha.qual b).mul (hb.qual b)
    · change Grade ρ Λ L (divergenceCount (erase A)+divergenceCount (erase B))
        (p*c A*c B) (W.view (u A*u B) b t) x
      rw [W.product]
      have e:clipped (W.view (u A)) b t=W.view (u A) b t:=by simp [clipped]
      have e':clipped (W.view (u B)) b t=W.view (u B) b t:=by simp [clipped]
      have A₀:UMat (clipped (W.view (u A)) b):=ha.qual b
      have B₀:UMat (clipped (W.view (u B)) b):=hb.qual b
      have Hs:=A₀.smooth (t:ℝ)
      have Ht:=B₀.smooth (t:ℝ)
      have Hg:=A₀.goodJets ρ x (t:ℝ)
      have Hh:=B₀.goodJets ρ x (t:ℝ)
      rw [e] at Hs Hg
      rw [e'] at Ht Hh
      exact grade_product hΛp (hpos A) (hpos B) _ _ Hs Ht Hg Hh (ha.grade b t) (hb.grade b t)
  | integral A ha=>
    refine ⟨fun b=>?_,fun b t=>?_⟩
    · have he:(clipped (W.view (u (.integral A))) b)=clipped (primitive r (W.view (u A))) b:=by
        funext t
        exact W.integral _ _ _
      rw [he]
      exact uniform_primitive r _ (W.fiber (u A)) ha.qual b
    · change Grade ρ Λ L (divergenceCount (erase A)) (2*c A) (W.view (I (u A)) b t) x
      rw [W.integral]
      exact physical_prefix_grade hΛp (hpos A) hr hr1 _ _ _ ha.grade (W.fiber (u A)) ha.qual
  | gradDiv A ha=>
    refine ⟨fun b=>?_,fun b t=>?_⟩
    · have he:(clipped (W.view (u (.gradDiv A))) b)=
        (fun t=>actualGradDiv ρ (clipped (W.view (u A)) b t)):=by
        funext t; exact W.div _ _ _
      rw [he]
      exact (ha.qual b).gradDiv ρ
    · change Grade ρ Λ L (divergenceCount (erase A)+1) (d*c A) (W.view (G (u A)) b t) x
      rw [W.div]
      have e:clipped (W.view (u A)) b t=W.view (u A) b t:=by simp [clipped]
      have Hs:Smooth (W.view (u A) b t):=e ▸ (ha.qual b).smooth (t:ℝ)
      have Hg:GoodJets (W.view (u A) b t) ρ x:=e ▸ (ha.qual b).goodJets ρ x (t:ℝ)
      exact grade_div_full hρ hΛ (hpos A) hLΛ x _ Hs Hg (ha.grade b t)
  | adjGradDiv A ha=>
    refine ⟨fun b=>?_,fun b t=>?_⟩
    · have he:(clipped (W.view (u (.adjGradDiv A))) b)=
        (fun t=>tr (actualGradDiv ρ (tr (clipped (W.view (u A)) b t)))):=by
        funext t; exact W.adjDiv _ _ _
      rw [he]
      exact (((ha.qual b).tr).gradDiv ρ).tr
    · change Grade ρ Λ L (divergenceCount (erase A)+1) (d*c A) (W.view (H (u A)) b t) x
      rw [W.adjDiv]
      have e:clipped (W.view (u A)) b t=W.view (u A) b t:=by simp [clipped]
      have Hs:Smooth (W.view (u A) b t):=e ▸ (ha.qual b).smooth (t:ℝ)
      have Hg:GoodJets (W.view (u A) b t) ρ x:=e ▸ (ha.qual b).goodJets ρ x (t:ℝ)
      exact transpose_grade (grade_div_full hρ hΛ (hpos A) hLΛ x _
        (tr_smooth _ Hs) (transpose_good Hg) (transpose_grade (ha.grade b t)))

end
end ColdStartV13.SignedAngularPhysicalExpressionGrade
#print axioms ColdStartV13.SignedAngularPhysicalExpressionGrade.physical_expression

end

section
-- Module fragment terminal_complete
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularSkewRule ColdStartV13.SignedAngularMixedPartial
open ColdStartV13.SignedAngularIterationCommute ColdStartV13.ClockDivergenceSobolev
open ColdStartV13.VisitGaussianOutputPrice ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianAdmissible
namespace ColdStartV13.SignedAngularTerminalComplete
noncomputable section
variable {ι β α:Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype α]
local notation "E"=>V ι

omit [DecidableEq β] in
theorem without_carried {ρ Λ C:ℝ} {s m:ℕ} {T:α→β→E→ℝ}
    (h:Complete ρ Λ s m C T):
    Operator ρ Λ s m C T:=by
  have H:=reindex_operator (Equiv.prodPUnit α).symm (Equiv.prodPUnit β).symm (h PUnit.{1})
  have he:reindex (Equiv.prodPUnit α).symm (Equiv.prodPUnit β).symm (lift PUnit.{1} T)=T:=by
    funext i j z
    simp [reindex,lift]
  exact he ▸ H

/-- Attach the true angle derivative to the terminal random Sobolev
operator estimate. Once the expression tree supplies its last
transposed coefficient bound, all remaining Gaussian integrations,
polynomial growth requirements, and vector-valued L² follow. -/
theorem angular_output_of_complete (U:β→ι→ℝ×E→ℝ) (force:ℝ×E→V β)
    (S:Set (ℝ×E)) (hS:IsOpen S) (k m:ℕ) (z:ℝ) {ρ Λ C:ℝ}
    (hρ:ρ^2≤1) (hΛ:1≤Λ) (hz:∀p:E,(z,p)∈S)
    (hU:∀(j:β)(i:ι)(p:ℝ×E),p∈S→ContDiffAt ℝ (k+1:ℕ) (U j i) p)
    (hEq:∀(j:β)(t:ℝ)(p:E),(t,p)∈S→
      deriv (fun s=>force (s,p) j) t=ρ^2*noiseDiv univ (fun i w=>U j i (t,w)) p)
    (hD:∀p:E,ContDiffAt ℝ (k+1:ℕ) (fun t=>force (t,p)) z)
    (hGood:∀j i,Good (fun p:E=>zj k (U j i) (z,p)))
    (hPrice:Complete ρ Λ 1 m C (fun j i p=>zj k (U j i) (z,p))):
    let Q:=fun p:E=>iteratedDeriv (k+1) (fun t=>force (t,p)) z
    MemLp Q 2 (gaussian ι) ∧ (∫ p,‖Q p‖^2 ∂gaussian ι)≤
      (Fintype.card β:ℝ)*(1+Λ^2)*C^2:=by
  intro Q
  let T:=fun j (i:ι) (p:E)=>zj k (U j i) (z,p)
  have H:=output_price hρ hΛ m T hGood (without_carried hPrice)
  have he(j:β)(p:E):iteratedDeriv (k+1) (fun t=>force (t,p) j) z=
      ρ*(ρ*divergence (T j) p):=by
    have hc:ContinuousAt (fun t:ℝ=>(t,p)) z:=continuousAt_id.prodMk continuousAt_const
    have hEv:(deriv (fun t=>force (t,p) j))=ᶠ[𝓝 z](fun t=>ρ^2*noiseDiv univ (fun i w=>U j i (t,w)) p):=
      (hc.eventually (hS.mem_nhds (hz p))).mono (fun t ht=>hEq j t p ht)
    rw [iteratedDeriv_succ',hEv.iteratedDeriv_eq k,iteratedDeriv_const_mul_field,
      iterated_angular_divergence (U j) S hS k z p (hz p) (hU j)]
    change ρ^2*divergence (T j) p=ρ*(ρ*divergence (T j) p)
    ring
  have hQ:Q=(fun p:E=>WithLp.toLp 2 (fun j=>ρ*(ρ*divergence (T j) p))):=by
    funext p
    apply PiLp.ext
    intro j
    let L:V β→L[ℝ]ℝ:=EuclideanSpace.proj j
    change L (iteratedDeriv (k+1) (fun t=>force (t,p)) z)=_
    have hL:=L.iteratedFDeriv_comp_left (hD p) le_rfl
    have hE:iteratedDeriv (k+1) (L ∘ fun t=>force (t,p)) z=
        L (iteratedDeriv (k+1) (fun t=>force (t,p)) z):=by
      rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,hL]
      rfl
    rw [←hE]
    exact he j p
  exact hQ ▸ H
end
end ColdStartV13.SignedAngularTerminalComplete
#print axioms ColdStartV13.SignedAngularTerminalComplete.angular_output_of_complete
end

section
-- Module fragment terminal_grade
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev
open ColdStartV13.ClockMatrixInverse ColdStartV13.ClockAllSlotMatrixProduct
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularJoinLayout
open ColdStartV13.SignedAngularOperatorRestrict ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianOperator
namespace ColdStartV13.SignedAngularTerminalGrade
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "K"=>Option Bool×ι
local notation "N"=>Bool×ι

def centerOutput : ι↪K:=⟨fun i=>(none,i),fun _i _j h=>congrArg Prod.snd h⟩

def terminalSplit : Slots (Fin 0)≃PUnit.{1}⊕PUnit.{1}:=
  (Equiv.sumCongr (Equiv.emptySum _ _) (Equiv.refl _)).trans (Equiv.sumComm _ _)

/-- The terminal transpose test reads the force output from the
orthogonally padded center row and emits only original Gaussian
columns. No integration over the center is introduced. -/
theorem terminal_split_grade {A:Mat K} {ρ Λ C:ℝ} {L m:ℕ} {x:E}
    (H:Grade ρ Λ L m C A x) (hb:1+2*m≤2*L):
    Complete ρ Λ 1 m C (fun (j:ι) (k:N) (z:W)=>
      A (centerOutput j) (twoCoordinates k) (includeBlock none x+twoBlocks z)):=by
  have h:=H 0 1 (by omega) PUnit.{1} PUnit.{1} terminalSplit
  let ep:= (Equiv.punitArrowEquiv K).symm
  have H₀:=complete_relabel ep ep h
  have H₁:=restrict_complete centerOutput twoCoordinates H₀
  have hE:reindex ep ep (layout terminalSplit (locatedJet A ρ x 0))=
      (fun (i j:K) z=>A i j (includeBlock none x+twoBlocks z)):=by
    funext i j z
    rfl
  rw [hE] at H₁
  simpa only [Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one] using H₁
end
end ColdStartV13.SignedAngularTerminalGrade
#print axioms ColdStartV13.SignedAngularTerminalGrade.terminal_split_grade
end

section
-- Module fragment term_terminal
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev
open ColdStartV13.SignedAngularActualTerms ColdStartV13.SignedAngularExactTape
open ColdStartV13.SignedAngularDerivativeTree ColdStartV13.SignedAngularGradedTape
open ColdStartV13.SignedAngularTreePrice
open ColdStartV13.SignedAngularTerminalGrade ColdStartV13.SignedAngularSumTerms
open ColdStartV13.SignedAngularLeafGrade ColdStartV13.SignedAngularGradeProduct
open ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianCarriedOperator
open ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.ClockMatrixInverse ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.SignedAngularBranching (Atom signed_tape_shape)
open ColdStartV13.ClockAllSlotMatrixProduct (Slots)
namespace ColdStartV13.SignedAngularTermTerminal
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "N"=>Bool×ι
local notation "K"=>Option Bool×ι

def forceRows (x:E) (A:Mat K) (i:ι) (n:N) (w:W):ℝ:=
  A (centerOutput i) (twoCoordinates n) (includeBlock none x+twoBlocks w)

theorem only_one_loss_per_angle (T₀:T) {k:ℕ} (h:T₀∈iterated diffAtom source k):
    divergenceCount (erase T₀)≤k:=by
  rw [erase_list] at h
  obtain ⟨S,h₀,h₁⟩:=List.mem_flatMap.mp h
  have hS:erase S∈ColdStartV13.SignedAngularBranching.source:=by
    rw [←erase_source]
    exact List.mem_map_of_mem h₀
  have hT:erase T₀∈tape ColdStartV13.SignedAngularBranching.dAtoms (erase S) k:=by
    rw [←erase_iter S k]
    exact List.mem_map_of_mem h₁
  have H:=tape_divergences _ ColdStartV13.SignedAngularBranching.step_divergence _ _ _ hT
  rw [(ColdStartV13.SignedAngularBranching.source_sizes _ hS).2,zero_add] at H
  exact H

/-- This last summation needs only the actual per-node grades: it never gives
one factor of cardinality for each term or each derivative. The sole
dimension factor occurs in the subsequent force-row Gaussian L² estimate. -/
theorem terminal_terms {ρ Λ C:ℝ} (hΛ:0<Λ) {x:E} {L k:ℕ} (hkl:k<L)
    (F:T→Mat K) (base:Atom→ℝ) (pc ic dc:ℝ)
    (hC:3≤C) (hBase:∀a,0<base a ∧ base a≤C)
    (hp:0<pc ∧ pc≤C) (hi:0 < ic ∧ ic≤C) (hd:0<dc ∧ dc≤C)
    (hCk:((4*(18+32*k):ℕ):ℝ)≤C)
    (H:∀U∈iterated diffAtom source k,Grade ρ Λ L (divergenceCount (erase U))
      (price base pc ic dc (erase U)) (F U) x)
    (hG:∀U∈iterated diffAtom source k,GoodJets (F U) ρ x):
    Complete ρ Λ 1 k (C^(19+33*k))
      (fun j n z=>((iterated diffAtom source k).map (fun U=>forceRows x (F U) j n z)).sum):=by
  let cost U:=price base pc ic dc (erase U)
  let loss (U:T):=divergenceCount (erase U)
  have costPos(U:T):0<cost U:=by
    change 0<price base pc ic dc (erase U)
    generalize erase U = Q
    induction Q with
    | atom a=>exact (hBase a).1
    | product A B hA hB=>exact mul_pos (mul_pos hp.1 hA) hB
    | integrate A hA=>exact mul_pos hi.1 hA
    | gradDiv A hA=>exact mul_pos hd.1 hA
  apply complete_term_sum hΛ.le 1 k _ (fun U=>forceRows x (F U)) cost loss
    (fun _ _=>costPos _) (fun _ hu=>only_one_loss_per_angle _ hu)
  · intro U hu j n
    let v:Slots (Fin 0)→K
      | .inl (.inl z)=>Fin.elim0 z
      | .inl (.inr _)=>centerOutput j
      | .inr _=>twoCoordinates n
    exact hG U hu 0 v
  · intro U hu
    have hLoss:loss U≤k:=only_one_loss_per_angle U hu
    have hSlot:1+2*loss U≤2*L:=by omega
    exact terminal_split_grade (H U hu) hSlot
  · exact physical_price base hC (fun a=>⟨(hBase a).1.le,(hBase a).2⟩) ⟨hp.1.le,hp.2⟩
      ⟨hi.1.le,hi.2⟩ ⟨hd.1.le,hd.2⟩ k hCk
end
end ColdStartV13.SignedAngularTermTerminal
#print axioms ColdStartV13.SignedAngularTermTerminal.only_one_loss_per_angle
#print axioms ColdStartV13.SignedAngularTermTerminal.terminal_terms

end

section
-- Module fragment rms_price
open ColdStartV13.SignedAngularNumericGrade
namespace ColdStartV13.SignedAngularRmsPrice
noncomputable section

/-- Explicit original √d times L^{O(L)} price, in which ρ was frozen
and no ar or dimension factor from any intermediate carried slot
is charged. -/
theorem numerical_terminal {L k d:ℕ} (hk:k<L) :
    (d:ℝ)*(1+weight L^2)*(bound L^(19+33*k))^2≤
      (Real.sqrt (d:ℝ)*bound L^(33*L))^2:=by
  have H:=grade_compatible L
  have hC:3≤bound L:=H.2.2.2.2.1
  have hΛ:0≤weight L:=zero_le_one.trans H.1
  have hΛC:weight L≤bound L:=H.2.2.2.2.2.1
  have hC₁:1≤bound L:=by linarith
  have hC₀:0≤bound L:=zero_le_one.trans hC₁
  have hC₂:3≤bound L^2:=(show (3:ℝ)≤3^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hC 2)
  have hC₄:1+weight L^2≤bound L^4:=by
    have hh:=pow_le_pow_left₀ hΛ hΛC 2
    have hp:=mul_le_mul_of_nonneg_right hC₂ (sq_nonneg (bound L))
    calc
      _≤1+bound L^2:=by linarith
      _≤3*bound L^2:=by linarith
      _≤_:=hp.trans_eq (by ring)
  have he:4+(19+33*k)*2≤(33*L)*2:=by omega
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul]
  calc
    _≤(d:ℝ)*bound L^4*bound L^((19+33*k)*2):=by gcongr
    _=(d:ℝ)*bound L^(4+(19+33*k)*2):=by rw [pow_add,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC₁ he) (Nat.cast_nonneg _)

end
end ColdStartV13.SignedAngularRmsPrice
#print axioms ColdStartV13.SignedAngularRmsPrice.numerical_terminal

end
