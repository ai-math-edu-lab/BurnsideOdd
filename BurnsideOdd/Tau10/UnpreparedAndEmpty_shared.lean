import BurnsideOdd.Tau10.UnpreparedAndEmpty_supported

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR Ind S71 S71c L510 SideQ Thin Sp12U WindowBranches RowConstruction

variable {α : Type*} {C : RankCtx α}

theorem shared_guard (K : TC.Std C) (hs : C.S≤C.τ) {θ : ℕ} {X R R' P u S T A A' g V V' : List α}
    (H : C.WordHyp θ (X++R)) (H' : C.WordHyp θ (X++R'))
    (old : C.LongOcc θ (X++R) P u S) (fixed : C.LongOcc θ (X++R') P u T)
    (early : P.length+u.length<X.length)
    (hat : C.HatOcc P u S A g V) (hat' : C.HatOcc P u T A' g V') :
    ∃ W J J', SharedEnd ((TState.ofWord C θ (X++R)).sys C)
      ((TState.ofWord C θ (X++R')).sys C) W J J' P.length := by
  let i := P.length
  have ez : EndIn C θ (X++R) X i := by
    refine ⟨u,S,?_,early⟩
    have e : (X++R).take i=P := by rw [old.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨W,J,J',l,r,hW⟩ := longStarts_split (R':=R') ez
  have l₁ : (TState.ofWord C θ (X++R)).labels=(W++[i])++J := by rw [TState.ofWord_labels K.ax H,l];simp
  have l₂ : (TState.ofWord C θ (X++R')).labels=(W++[i])++J' := by rw [TState.ofWord_labels K.ax H',r];simp
  have bound (c) (hc : c∈W++[i]) : c ≤ i := by
    rcases List.mem_append.mp hc with h|h
    · exact (hW c h).1.le
    · exact (List.mem_singleton.mp h).le
  have lbl (c) (hc : c∈W++[i]) : c∈(TState.ofWord C θ (X++R)).labels := l₁ ▸ List.mem_append_left _ hc
  refine ⟨_,J,J',H.sysAx K.ax,H'.sysAx K.ax,l₁,l₂,?_,by simp [i],?_⟩
  · intro ρ nr sub q mem z B
    have labs := fun c hc => And.intro (lbl c (sub c hc)) (bound c (sub c hc))
    by_cases qi : q=i
    · subst q;by_cases on : i∈ρ
      · constructor
        · intro first
          obtain ⟨z',b',second⟩ := (H'.sysAx K.ax).exists_side
            (show i∈(TState.ofWord C θ (X++R')).labels by rw [l₂];simp) nr
          obtain ⟨rfl,rfl⟩ := supported_guard K H H' ez old fixed hat hat' nr labs on first second
          exact second
        · intro second
          obtain ⟨z',b',first⟩ := (H.sysAx K.ax).exists_side (lbl i mem) nr
          obtain ⟨rfl,rfl⟩ := supported_guard K H H' ez old fixed hat hat' nr labs on first second
          exact first
      · exact Seam5.side_agree_noturn K H H' ez nr labs on (lbl i mem) le_rfl z B
    · exact side_before K hs H H' ez nr labs (lbl q mem) (lt_of_le_of_ne (bound q mem) qi) z B
  · cases s : succOf i (W++[i]) with
    | none => rfl
    | some q =>
      have ord := TState.ofWord_sorted K.ax H
      rw [l₁] at ord
      have := ofWord_succOf_lt _ (List.pairwise_append.mp ord).1 s
      have := bound q (succOf_mem _ s)
      omega

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def SharedGuard (a : Layout w) (o : Bool) (i : ℕ) : Prop :=
  let C := ctxR s.val
  ∃ W J J', SharedEnd ((TState.ofWord C 53 (a.rawWord o)).sys C)
    ((TState.ofWord C 53 (a.operand o)).sys C) W J J' i

theorem physical_shared (odd : n%2=1) (floor : 377≤n) (a : Layout w) (o : Bool)
    {L z S : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.rawWord o) L z S)
    (before : L.length+z.length<(armPrefix a o).length) (hats : SameHat a o L z S) :
    SharedGuard a o L.length := by
  obtain ⟨SF,P₀,P₁,g,S₀,S₁,word,raw,fixed⟩ := hats
  obtain ⟨⟨R,e⟩,⟨R',e'⟩⟩ := arm_prefixes a o
  have oc₀ := e ▸ oc
  obtain ⟨T,oc₁⟩ := L519.longOcc_common_prefix (R':=R') oc₀ before
  have same : T=SF := List.append_cancel_left (as:=L++z) (oc₁.1.symm.trans (e'.trans word))
  subst T
  have scanX : a.cuts.X∈S47.SCan (ctxR s.val) ((n:ℚ)-115) := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  have scan : a.rawWord o∈S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
    cases o
    · exact scanX
    · simpa only [Layout.rawWord,ite_true,ctxR_winv] using GapMid.scan_winv_ctxR s.val
        (by omega) (by decide) (by omega) scanX
  have rawHyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  have can : a.operand o∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases o
    · exact a.ops.fixedA
    · exact inverse_fixed a odd floor
  have ⟨fixedHyp,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  unfold SharedGuard
  rw [←e,←e']
  exact shared_guard (ctxR_std s.val (by decide) (by omega)) le_rfl (e ▸ rawHyp) (e' ▸ fixedHyp) oc₀ oc₁ before raw fixed

end BurnsideOdd.TenRows.UnpreparedAndEmpty
