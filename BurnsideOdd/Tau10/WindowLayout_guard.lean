import BurnsideOdd.Sp12AZOff

namespace BurnsideOdd.WindowGuard

open RankCtx

variable {α : Type*} {C : RankCtx α}

theorem recut_vertex (ax : C.Axioms)
    {P L D₁ D₂ D₃ keep residual moved trim : List α} (exterior : P = L ++ D₁)
    (tri : C.Tri D₁ D₂ D₃) (splitOut : D₃ = keep ++ residual ++ moved)
    (ht : trim ++ moved = D₂) (t : List α) :
    C.cls ((L ++ keep) ++ residual ++ t) = C.cls P * C.cls (trim ++ t) := by
  have base : C.cls ((L ++ keep) ++ residual) =
      C.cls P * C.cls trim := by
    apply mul_right_cancel (b := C.cls moved)
    have old := ax.tri_cls _ _ _ tri
    calc
      _ = C.cls L * C.cls D₃ := by
        rw [splitOut]
        simp only [ax.cls_append,mul_assoc]
      _ = _ := by
        have trimClass := congrArg C.cls ht
        rw [ax.cls_append] at trimClass
        rw [← old,exterior,ax.cls_append,← trimClass]
        simp only [mul_assoc]
  rw [ax.cls_append,base,ax.cls_append,mul_assoc]

theorem displaced_mark (ax : C.Axioms) {a P Q R S K : List α} (root : a ∈ C.Root)
    (short : P ++ (List.replicate C.τ a).flatten ++ R ∈ C.Can)
    (long : Q ++ (List.replicate C.τ a).flatten ++
      (K ++ (List.replicate C.τ a).flatten ++ S) ∈ C.Can)
    (vertex : C.cls (P ++ (List.replicate C.τ a).flatten ++ K) = C.cls Q) :
    P ++ (List.replicate C.τ a).flatten ++ K = Q := by
  have mix := ax.ih_11 a root _ _ _ _ C.τ le_rfl short long
  exact ax.left_determined (Z := S) root (by simpa only [List.append_assoc] using mix) long vertex

theorem cert_off_of_cap {ι β : Type*} [DecidableEq ι] {Y : SideSys ι β}
    (ax : Y.Ax) {a q : ι} {lam idx : ℕ → ℕ}
    (adj : succOf a Y.labels = some q) (active : Y.EssNonIso a q)
    (cap : ∀ γ z d, γ.Nodup → (∀ c ∈ γ, c ∈ Y.labels) → q ∉ γ →
      Y.Side γ q z d → 2*z.length ≤ lam (idx 1)*d) :
    Y.CertR lam idx a q false := by
  rcases SideSys.certR_or_uncertR ax lam idx adj active false with h | h
  · exact h
  obtain ⟨γ,z,d,nd,sub,off,side,bad⟩ := SideSys.uncertR_long ax h
  exact False.elim ((Nat.not_lt_of_ge (cap γ z d nd sub (by simpa using off) side)) bad)

open L510 Blk Thin S71c Sp12U

theorem short_corners_of_sep {s : TState ℕ α} {g q N : ℕ}
    (K : TC.Std C) (hs : s.InvG C) (nd : s.labels.Nodup) (bd : s.Bounded C)
    (adj : succOf g s.labels = some q)
    {P x k y S b Q l j r T c M : List α}
    (og : s.Occ C g P x k y S b) (oq : s.Occ C q Q l j r T c)
    (sep : C.Sep M) (gap : S = M ++ ((l ++ j ++ r) ++ T))
    (short : (l ++ j ++ r).length < N*c.length) :
    (∀ γ z z' B B', γ.Nodup → g ∉ γ → s.Side C γ g z B →
      s.Side C (toggle q γ) g z' B' → z.length=z'.length) ∧
    Sp12AZ.Corners (s.sys C) g q N (C.S+C.τ+1) := by
  have stable := TState.sep_inert_kept K.ax K.S1 K.Sle K.τS hs nd adj og oq sep gap
  have bare {z B} (side : s.Side C [] q z B) : z = l ++ j ++ r ∧ B = c.length := by
    obtain ⟨Q',l',r',T',c',oq',ez,eb⟩ :=
      TState.side_occ_data K.ax K.S1 K.Sle K.τS hs (by simp) (by simp) oq side
    change s.Occ C q Q' l' j r' T' c' at oq'
    obtain ⟨_,el,_,er,_,_⟩ := TState.occ_unique K.ax oq' oq
    exact ⟨by rw [ez,el,er],eb⟩
  refine ⟨stable.1,?_,?_,?_⟩
  · intro z B side
    obtain ⟨rfl,rfl⟩ := bare side
    exact short
  · intro z B side
    change s.Side C [g] q z B at side
    obtain ⟨u,B₀,h₀⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS hs nd bd
      (succOf_mem _ adj) (List.nodup_nil : ([] : List ℕ).Nodup)
    have leq := stable.2 [] u z B₀ B (by simp) (by simp) h₀
      (by simpa [toggle] using side)
    have beq := Blk.side_B K.ax K.S1 K.Sle K.τS hs (by simp : [g].Nodup) oq side
    rw [← leq,(bare h₀).1,beq]
    exact short
  · intro f sf u z B B' h₀ side
    have qf : q ≠ f := succOf_ne _ nd sf
    have off : q ∉ [f] := by simpa using qf
    obtain ⟨Q',l',r',T',c',oq',ez,_⟩ :=
      TState.side_occ_data K.ax K.S1 K.Sle K.τS hs (by simp) off oq side
    have changeFar := (TState.occ_run_len K.ax K.S1 K.Sle K.τS hs nd
      (by simp) off oq oq').2.2.2
    have lim := changeFar (by
      intro i hi
      obtain rfl : i=f := by simpa using hi
      exact succOf_asymm _ nd sf)
    rw [ez,(bare h₀).1,(bare h₀).2]
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using lim

theorem kept_guard_of_common_prefix {θ : ℕ} {A P u S : List α} {lam idx : ℕ → ℕ}
    (tie : ℕ → Bool) (ax : C.Axioms) (root : RootNotInv C) (H : C.WordHyp θ A)
    (cutoff : C.S + C.τ + 1 ≤ θ) (occ : C.LongOcc θ A P u S)
    (common : P ++ u <+: C.canR θ lam idx tie A) :
    P.length ∉ C.canCfgW θ lam idx tie A := by
  classical
  intro on
  let cfg := C.canCfgW θ lam idx tie A
  have someOn : ∃ c, c ∈ cfg := ⟨P.length,on⟩
  let f := Nat.find someOn
  have first : f ∈ cfg := Nat.find_spec someOn
  have least : ∀ c ∈ cfg, f ≤ c := fun _ hc => Nat.find_min' someOn hc
  have label : f ∈ (TState.ofWord C θ A).labels := (SideSys.mem_canCfg.mp first).1
  obtain ⟨F,x,k,y,R,b,fo⟩ := TState.occ_exists (TState.ofWord_invG ax H) label
  obtain ⟨eqF,flong⟩ := TState.ofWord_occ ax H fo
  have fat : OccAt C θ A f (x ++ k ++ y) := ⟨F,R,flong,eqF⟩
  have gat : OccAt C θ A P.length u := ⟨P,S,occ,rfl⟩
  have endLe : f + (x ++ k ++ y).length ≤ P.length + u.length := by
    rcases (least _ on).lt_or_eq with lt | eq
    · exact (fat.lt_end ax (by omega) gat lt).le
    · rw [eq] at fat ⊢
      rw [fat.unique gat]
  obtain ⟨_,hb,fb,kb⟩ := occAux_data _ _ _ fo
  obtain ⟨c,hc,fc,big⟩ := flong.2.2
  have base := ax.root_length_eq hb hc fb fc (by simp only [List.length_append]; omega)
  rw [base] at big
  have width := (Nat.mul_le_mul_right b.length cutoff).trans big
  have original : P ++ u <+: A := ⟨S,occ.1.symm⟩
  apply P719.visL_occ ax root H tie first least fo
  apply (List.prefix_of_prefix_length_le (List.take_prefix _ _) original ?_).trans common
  rw [List.length_take,List.length_append]
  omega

theorem certify_short_corners {ι β : Type*} [DecidableEq ι] {Y : SideSys ι β}
    (ax : Y.Ax) {g q : ι} {n : ℕ} {lam idx : ℕ → ℕ}
    (floor : 377 ≤ n) (threshold : 2*(n-115) ≤ lam (idx 1))
    (adj : succOf g Y.labels = some q) (active : Y.EssNonIso g q)
    (corners : Sp12AZ.Corners Y g q ((n+73)/2) 21) :
    Y.CertR lam idx g q false := by
  apply cert_off_of_cap ax adj active
  intro γ z d nd sub off side
  have small := Sp12AZ.off_of_corners ax adj corners γ ⟨nd,sub⟩ off z d side
  have cut : 2*(((n+73)/2)+21) ≤ lam (idx 1) := by omega
  calc
    2*z.length ≤ 2*((((n+73)/2)+21)*d) := Nat.mul_le_mul_left _ small.le
    _ = (2*(((n+73)/2)+21))*d := (Nat.mul_assoc ..).symm
    _ ≤ lam (idx 1)*d := Nat.mul_le_mul_right _ cut

theorem turned_guard_of_certified_off {α : Type*} [LinearOrder α] {C : RankCtx α} {θ : ℕ}
    {Z A P u S S' : List α} {W U V : List ℕ} {lam m : ℕ → ℕ}
    (ax : C.Axioms) (H : C.WordHyp θ Z) (HA : C.WordHyp θ A)
    (top : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ lam (m 1))
    (occ : C.LongOcc θ Z P u S) (occ' : C.LongOcc θ A P u S')
    (h : SharedEnd ((TState.ofWord C θ Z).sys C) ((TState.ofWord C θ A).sys C) W U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord C θ Z).labels=some q →
      ¬ (TState.ofWord C θ Z).EssNonIso C P.length q)
    (keep : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q → ∀ γ z z' B B',
      γ.Nodup → P.length ∉ γ → (TState.ofWord C θ A).Side C γ P.length z B →
      (TState.ofWord C θ A).Side C (toggle q γ) P.length z' B' → z.length=z'.length)
    (off : ∀ q, succOf P.length (TState.ofWord C θ A).labels=some q →
      ((TState.ofWord C θ A).sys C).EssNonIso P.length q →
      ((TState.ofWord C θ A).sys C).CertR lam m P.length q false)
    (on : P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m Z) Z) :
    P.length ∈ C.canCfgW θ lam m (C.tieC θ lam m A) A := by
  classical
  let a := P.length
  let X := (TState.ofWord C θ Z).sys C
  let Y := (TState.ofWord C θ A).sys C
  have az := (TState.ofWord_occ_of_long ax H occ).1
  have aa := (TState.ofWord_occ_of_long ax HA occ').1
  have offX (q) (s : succOf a X.labels=some q) (e : X.EssNonIso a q) : X.CertR lam m a q false :=
    (iso q s e).elim
  have offY (q) (s : succOf a Y.labels=some q) (e : Y.EssNonIso a q) :
      Y.CertR lam m a q false := off q s e
  obtain ⟨nu,nv,mu,mv,win⟩ := (mem_canCfgW_iff ax H _ az).mp on
  obtain ⟨rB,pB,nuB,nvB,tdB⟩ := C.tieData_exists ax HA top aa
  obtain ⟨muB,mvB,_⟩ := tdB.minUV
  have eu : nu=nuB := le_antisymm (mu.2 _ (h.symm.lenU_kept offX keep muB.1))
    (muB.2 _ (h.lenU offY iso mu.1))
  have ev : nvB≤nv := mvB.2 _ (h.lenV offY iso mv.1)
  have goal : Y.WinsV lam m (C.tieC θ lam m A a=false) a := by
    refine ⟨nuB,nvB,muB,mvB,?_⟩
    rcases win with lt|⟨eq,tie⟩
    · exact Or.inl (by omega)
    by_cases better : nvB<nuB
    · exact Or.inl better
    have equalV : nvB=nv := by omega
    subst nuB
    subst nvB
    refine Or.inr ⟨eq,?_⟩
    have bit : C.tieC θ lam m Z a=true := by
      cases b : C.tieC θ lam m Z a
      · exact absurd b tie
      · rfl
    unfold RankCtx.tieC at bit ⊢
    obtain ⟨r,p,U₀,V₀,td,arc⟩ := of_decide_eq_true bit
    have eU := LeastOf.unique td.minUV.1 mu
    have eV := LeastOf.unique td.minUV.2.1 mv
    subst U₀
    subst V₀
    obtain ⟨b,hb,fb,big⟩ := occ.2.2
    have theta := H.θ_low
    have overlap := le_trans (Nat.mul_le_mul_right b.length (show C.τ+1≤θ by omega)) big
    obtain ⟨er,ep⟩ := RankCtx.TieData.point_left ax H HA td tdB
      ⟨P,u,S,u,S',u,[],[],b,occ,rfl,occ',rfl,by simp,by simp,hb,fb,overlap⟩
      (fun LU LV LU' LV' m₁ m₂ => by
        obtain ⟨_,_,l,v⟩ := (HA.sysAx ax).markL_unique aa (h.markL offY iso muB mvB m₁) m₂
        exact ⟨l,v⟩)
    have yes : ∃ r p U V, C.TieData θ lam m A a r p U V ∧
        (V<U ∨ U=V ∧ (tieCut C.inv (C.rel r) p).tieAbs C.inv=true) :=
      ⟨rB,pB,nu,nv,tdB,by simpa only [←er,←ep] using arc⟩
    rw [decide_eq_true yes];decide
  exact (mem_canCfgW_iff ax HA _ aa).mpr goal

end BurnsideOdd.WindowGuard

namespace BurnsideOdd.WindowGuard

open Ind RankR S71d Final

theorem direct_back_to_factor {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (odd : n % 2 = 1) (floor : 377 ≤ n) (spec : T.toTower.RelSpecUpTo k)
    {A W : Wd m} (can : A ∈ (DF T).Can) (step : P719a.TurnStep (ctxR T) A W)
    (scan : W ∈ S47.SCan (ctxR T) ((n : ℚ) - 106)) : canRw T (tieCR T) W = A := by
  have eqv := P719a.steps_eqv T (Relation.ReflTransGen.single step)
  have rel : (FreeGroup.mk A)⁻¹ * FreeGroup.mk W ∈ relN (setData T (DF T)).Rel (k+1) := by
    rw [relN_rankData T (tieCR T) (T.dec k)]
    exact eqv
  have cm := R557.Floor.N37.W.N37.S.Final.comp_ih8 T (T.dec k) (by decide)
    (by omega) odd spec A W
  have fix := R557.Floor.N37.W.N37.S.Final.comp_ih6 T (T.dec k) (by decide)
    (by omega) odd spec A can
  have direct := R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec k) (by decide)
    (by omega) odd spec W (S47.scan_mono (by norm_num; linarith) scan)
  exact direct.symm.trans ((cm.mp rel).symm.trans fix)

theorem anchored_stage_conflict {m n k : ℕ} (s : Final5.Stage3 m n 10 (k+1))
    (odd : n % 2 = 1) (floor : 377 ≤ n)
    {X A W P u S S' : Wd m} {I U V : List ℕ}
    (scanX : X ∈ S47.SCan (ctxR s.val) ((n : ℚ)-115))
    (scanW : W ∈ S47.SCan (ctxR s.val) ((n : ℚ)-106))
    (canonical : A ∈ (DF s.val).Can) (step : P719a.TurnStep (ctxR s.val) A W)
    (common : P ++ u <+: A) (on : GapMid.Turned s.val (tieCR s.val) X P u S)
    (occ : (ctxR s.val).LongOcc 53 W P u S')
    (shared : Sp12U.SharedEnd ((TState.ofWord (ctxR s.val) 53 X).sys (ctxR s.val))
      ((TState.ofWord (ctxR s.val) 53 W).sys (ctxR s.val)) I U V P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 53 X).labels = some q →
      ¬ (TState.ofWord (ctxR s.val) 53 X).EssNonIso (ctxR s.val) P.length q)
    (near : ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 53 W).labels = some q →
      ∃ Q l j r T c M : Wd m, (TState.ofWord (ctxR s.val) 53 W).Occ (ctxR s.val) q Q l j r T c ∧
        (ctxR s.val).Sep M ∧ S' = M ++ ((l ++ j ++ r) ++ T) ∧
        (l ++ j ++ r).length < ((n+73)/2)*c.length) : False := by
  classical
  let := fbOrd m
  let T := s.val
  have K := ctxR_std T (by decide) (by omega)
  have HX := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n; linarith) scanX
  have HW := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-106+74≤n; linarith) scanW
  obtain ⟨x,k₀,y,b,_,og⟩ := (TState.ofWord_occ_of_long K.ax HW occ).2
  let state := TState.ofWord (ctxR T) 53 W
  have both (q) (adj : succOf P.length state.labels=some q) :
      (∀ γ z z' B B', γ.Nodup → P.length ∉ γ → state.Side (ctxR T) γ P.length z B →
        state.Side (ctxR T) (toggle q γ) P.length z' B' → z.length=z'.length) ∧
      Sp12AZ.Corners (state.sys (ctxR T)) P.length q ((n+73)/2) 21 := by
    obtain ⟨Q,l,j,r,F,c,M,oq,sep,gap,short⟩ := near q adj
    exact short_corners_of_sep K (TState.ofWord_invG K.ax HW) (TState.ofWord_nodup K.ax HW)
      (TState.ofWord_bounded K.ax HW) adj og oq sep gap short
  have threshold : 2*(n-115) ≤ thr n 10 (mSeq 1) := by
    simp only [show mSeq 1=1 from m_values.1,thr,ite_true]
    omega
  have won := turned_guard_of_certified_off K.ax HX HW
    (thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)).1 on.1 occ shared iso
    (fun q adj => (both q adj).1)
    (fun q adj act => certify_short_corners (HW.sysAx K.ax) floor threshold adj act (both q adj).2)
    on.2
  have back := direct_back_to_factor T odd floor s.property.1 canonical step scanW
  have commonImage : P ++ u <+: canRw T (tieCR T) W := by rwa [back]
  exact kept_guard_of_common_prefix (tieCR T W) K.ax (S71c.rootNotInv_ctxR T (by omega) K.ax)
    HW (by change 10+10+1 ≤ 53; decide) occ commonImage won

open RankCtx S71 S71b S71c L510 Thin GapMid Sp12X

open private at_endIn pair_across from BurnsideOdd.Sp12XTwoSep in
theorem two_separator_decision10 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 53 (X++R)) (H' : (ctxR T).WordHyp 53 (X++R'))
    (hl : (ctxR T).LongOcc 53 (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 53 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 53 (X++R') i v → i<X.length → i+v.length ≤ U.length) :
    P.length ∈ (ctxR T).canCfgW 53 (thr n 10) mSeq (tieCR T (X++R)) (X++R) ↔
    P.length ∈ (ctxR T).canCfgW 53 (thr n 10) mSeq (tieCR T (X++R')) (X++R') := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  have hsep : C.Sep (GapMid.pw d 10) :=
    ⟨_,d,hd,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw]; exact le_rfl⟩
  have hguard : OccAt C 53 (X++R) P.length u := ⟨P,S,hl,rfl⟩
  have hu := clear₁ _ _ hguard before
  obtain ⟨S',hl'⟩ := L519.longOcc_common_prefix (R':=R') hl (by omega)
  let z := Nat.findGreatest (fun i => i ∈ (TState.ofWord C 53 (X++R)).labels) (X.length-1)
  have az : P.length ≤ z := Nat.le_findGreatest (by omega) (hguard.mem_labels K.ax H)
  have zm : z ∈ (TState.ofWord C 53 (X++R)).labels :=
    Nat.findGreatest_spec (by omega : P.length ≤ X.length-1) (hguard.mem_labels K.ax H)
  have zx : z<X.length := by have := Nat.findGreatest_le (P:=fun i => i ∈ (TState.ofWord C 53 (X++R)).labels) (n:=X.length-1); dsimp [z]; omega
  obtain ⟨v,ov⟩ := OccAt.of_label K.ax H zm
  have ez := at_endIn ov (lt_of_le_of_lt (clear₁ _ _ ov zx) fl)
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 53 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 53 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 53 (X++R) X i ∧ EndIn C 53 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have far {tail : List ℕ} {J : Wd m} (ord : (TState.ofWord C 53 (X++J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord C 53 (X++J)).labels=W++tail)
      (cl : ∀ i v, OccAt C 53 (X++J) i v → i<X.length → i+v.length ≤ U.length)
      {i v} (o : OccAt C 53 (X++J) i v) (hi : i<X.length) (HJ : C.WordHyp 53 (X++J)) : i ∈ W := by
    have ei := at_endIn o (lt_of_le_of_lt (cl _ _ o hi) fl)
    have ei' : EndIn C 53 (X++R) X i := ei.transfer
    have im : i ∈ (TState.ofWord C 53 (X++R)).labels := by rw [TState.ofWord_labels K.ax H]; exact ei'.mem
    have iz : i ≤ z := Nat.le_findGreatest (by omega) im
    have inL := o.mem_labels K.ax HJ
    rw [l] at inL ord
    rcases List.mem_append.mp inL with h | h
    · exact h
    · have := (List.pairwise_append.mp ord).2.2 _ zW _ h; omega
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have isolation {J : Wd m} {tail} (HJ : C.WordHyp 53 (X++J))
      (l : (TState.ofWord C 53 (X++J)).labels=W++tail)
      (cl : ∀ i v, OccAt C 53 (X++J) i v → i<X.length → i+v.length ≤ U.length)
      (a) (aw : a ∈ W) (b) (bw : b ∉ W) (su : succOf a (TState.ofWord C 53 (X++J)).labels=some b) :
      ¬ (TState.ofWord C 53 (X++J)).EssNonIso C a b := by
    obtain ⟨w,ow⟩ := OccAt.of_label K.ax HJ (succOf_mem_self _ su)
    obtain ⟨v',ov'⟩ := OccAt.of_label K.ax HJ (succOf_mem _ su)
    have bx : X.length ≤ b := by by_contra! lt; exact bw (far (TState.ofWord_sorted K.ax HJ) l cl ov' lt HJ)
    exact pair_across K (by change 4*10+10+2 ≤ 53; decide) (ctxR_can_winv T) (ctxR_tri_winv T) rfl eq sep hsep HJ ow ov'
      (cl _ _ ow (lt_of_le_of_lt (bounds _ aw).1 zx)) bx su
  have aw := far ord₁ e₁ clear₁ hguard before H
  have side : SideEqOn ((TState.ofWord C 53 (X++R)).sys C) ((TState.ofWord C 53 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have hle := clear₁ z _ ⟨P₀,S₀,long,pz⟩ zx
    let endz := z+(x++k₀++y).length
    let N := U.drop endz ++ F
    have sf : C.Sep N := sep_mono sep (List.suffix_append _ _).isInfix
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 10++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=(N++[])++GapMid.pw d 10++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rwa [hw,← e,List.drop_left] at this
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 53 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 53 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 53 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sf sb₁ sb₂ nd sub hi
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sf sb₂ sb₁ nd sub hi
  obtain ⟨hlam,_,_⟩ := thr_ok (by decide : 4 ≤ 10) (by omega : 32*10+14 ≤ n)
  exact marked_prefix K.ax hlam H H' hl hl' e₁ e₂ aw side (isolation H e₁ clear₁) (isolation H' e₂ clear₂)

theorem clipped_stage_conflict {m n k : ℕ} (s : Final5.Stage3 m n 10 (k+1))
    (odd : n%2=1) (floor : 377≤n) {Z U F d R R' P u S A : Wd m}
    (eq : Z=U++F++GapMid.pw d 10) (sep : (ctxR s.val).Sep F) (hd : d ∈ (ctxR s.val).Root)
    (scanX : Z++R ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (scanW : Z++R' ∈ S47.SCan (ctxR s.val) ((n:ℚ)-106))
    (canonical : A ∈ (DF s.val).Can) (step : P719a.TurnStep (ctxR s.val) A (Z++R'))
    (common : P++u <+: A) (on : Turned s.val (tieCR s.val) (Z++R) P u S) (before : P.length<Z.length)
    (clear₁ : ∀ i v, OccAt (ctxR s.val) 53 (Z++R) i v → i<Z.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR s.val) 53 (Z++R') i v → i<Z.length → i+v.length ≤ U.length) : False := by
  let T := s.val
  have K := ctxR_std T (by decide) (by omega)
  have HX := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n; linarith) scanX
  have HW := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-106+74≤n; linarith) scanW
  have won := (two_separator_decision10 T floor eq sep hd HX HW on.1 before clear₁ clear₂).mp on.2
  have back := direct_back_to_factor T odd floor s.property.1 canonical step scanW
  have hu := clear₁ _ _ ⟨P,S,on.1,rfl⟩ before
  have fl : U.length<Z.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  obtain ⟨_,occ⟩ := L519.longOcc_common_prefix (R':=R') on.1 (by omega)
  have commonImage : P++u <+: canRw T (tieCR T) (Z++R') := by rwa [back]
  exact kept_guard_of_common_prefix (tieCR T (Z++R')) K.ax (S71c.rootNotInv_ctxR T (by omega) K.ax)
    HW (by change 10+10+1 ≤ 53; decide) occ commonImage won

end BurnsideOdd.WindowGuard

namespace BurnsideOdd.WindowPassing

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

private theorem prefix_guard {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 53 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 53 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := WindowGuard.two_separator_decision10 T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem central_clear {W G L I R S : Wd m} {x y : Fin m × Bool} {b : ℕ} {v : Wd m}
    (word : W=G++(L++[x]++I++[y]++R)++S)
    (short : S47.Short (ctxR T) 53 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (high : OccAt (ctxR T) 53 W b v) (early : b < G.length+L.length+I.length+2) :
    b+v.length ≤ G.length+L.length := by
  by_contra! reach
  obtain ⟨c,hc,fc,big⟩ := high.root
  let Q := L++[x]++I++[y]++R
  have size : Q.length=L.length+I.length+2+R.length := by simp only [Q,List.length_append,List.length_singleton];omega
  have total : G.length+Q.length ≤ W.length := by rw [word];change G.length+Q.length ≤ (G++Q++S).length;simp
  by_cases left : b ≤ G.length
  · have eq : W=G++(L++[x])++(I++[y]++R++S) := by simpa only [List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=(L++[x]).length)
      left (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact near c hc (S47.frac_sub fc sub)
  by_cases right : G.length+Q.length ≤ b+v.length
  · let P := G++L++[x]++I
    have pl : P.length=G.length+L.length+I.length+1 := by simp only [P,List.length_append,List.length_singleton];omega
    have eq : W=P++([y]++R)++S := by simpa only [P,List.append_assoc] using word
    have sub := win_sub W (i:=b) (l:=v.length) (j:=P.length) (m:=([y]++R).length)
      (by omega) (by simp only [List.length_append,List.length_singleton];omega) high.end_le
    rw [high.win,win_of_eq eq] at sub
    exact far c hc (S47.frac_sub fc sub)
  have sub := win_sub W (i:=G.length) (l:=Q.length) (j:=b) (m:=v.length) (by omega) (by omega) total
  change W=G++Q++S at word
  rw [high.win,win_of_eq word] at sub
  exact (Nat.not_lt_of_ge big) (short c hc v sub fc)

theorem long_pair_guard {G L I R J J' d P u S : Wd m} {x y : Fin m × Bool}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (hd : d∈(ctxR T).Root) (powers : [x]++I++[y]=GapMid.pw d 10 ++ GapMid.pw d 10)
    (short : S47.Short (ctxR T) 53 (L++[x]++I++[y]++R))
    (near : ∀ c∈(ctxR T).Root, ¬FracPower c (L++[x]))
    (far : ∀ c∈(ctxR T).Root, ¬FracPower c ([y]++R))
    (scan : G++(L++[x]++I++[y]++R)++J ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : G++(L++[x]++I++[y]++R)++J' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (G++(L++[x]++I++[y]++R)++J) P u S)
    (before : P.length ≤ G.length+L.length) : False := by
  let F := GapMid.pw d 10
  let X := (G++L)++F++F
  have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
  have sz := congrArg List.length powers
  simp only [List.length_append,List.length_singleton,length_pw] at sz
  have xl : X.length=G.length+L.length+I.length+2 := by simp only [X,F,List.length_append,length_pw];omega
  have w (K : Wd m) : X++(R++K)=G++(L++[x]++I++[y]++R)++K := by
    change (G++L++GapMid.pw d 10++GapMid.pw d 10)++(R++K)=_
    simp only [List.append_assoc] at powers ⊢
    rw [← List.append_assoc (GapMid.pw d 10) (GapMid.pw d 10),← powers]
    simp only [List.append_assoc]
  have sep : (ctxR T).Sep F :=
    ⟨F,d,hd,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
  apply prefix_guard T spec odd hn (X:=X) (U:=G++L) (F:=F) (R:=R++J) (R':=R++J') rfl sep hd
    (by rwa [w]) (by rwa [w]) (by rw [w];exact turn) (by omega)
  all_goals
    intro b v oc early
    rw [List.length_append]
    exact central_clear T (w _) short near far oc (by omega)

end BurnsideOdd.WindowPassing
