import BurnsideOdd.Tau11.CountEleven_guard
import BurnsideOdd.Tau11.SpliceEleven

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls CertM
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem visible_zone (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 413 ≤ n) {L R R' a u z : Wd m}
    (scan : L++R ∈ S47.SCan C ((n:ℚ)-127)) (old : L++R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    {st p y q q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} {E : ℕ ≃ ℕ} {Lv : ℕ → Prop}
    (ad : CertP.AltDecFull T (L++R) q₀ Bk)
    (corr : Corr0 C 58 (L++R) (turnedX T (L++R)) (outW (L++R)) E Lv)
    (pref : ∀ j, Lv j → j<q₀ → E j=j)
    (win : ∀ x ∈ turnedX T (L++R), Lv x)
    (start : 0 < (turnedX T (L++R)).length →
      E ((turnedX T (L++R)).getD 0 0) ≤ CertP.remPos (L++R) q₀ Bk 0)
    (transport : TransportG T (L++R) E Lv)
    (oldcut : ∀ Y : Wd m, Y <+: L → Y <+: (outW (L++R)) → Y.length ≤ st)
    (first : OccAt C 58 (outW (L++R)) p z) (pst : st<p)
    (yl : Lv y) (ql : Lv q) (py : p<E y) (yq : E y<E q)
    (o : OccAt C 58 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 59*a.length ≤ u.length) (room : q+59*a.length ≤ L.length) :
    ZoneSide T (outW (L++R)) st (E q) := by
  classical
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)-127)+((7*11+4:ℕ):ℚ) ≤ n by push_cast; linarith) scan
  have hr : CertM.RunWordHyp C 58 (RankR.thr n 11) RankR.mSeq (RankR.tieCR T (L++R)) (L++R) :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  let X := L++R
  have pos := (ax.root_primitive a ha).length_pos
  have preC : X.take q₀ <+: outW X := by
    rcases Nat.eq_zero_or_pos (turnedX T X).length with zero | ht
    · rw [ad.1,zero]; simp [X,CanAlt.altWord]
    · obtain ⟨Rest,e,_⟩ := canRw_GD T ax H scan ad ht
      exact ⟨(Bk 0).D++Rest,by rw [e]; simp only [X,List.append_assoc]⟩
  have depth : q₀ ≤ q := by
    by_contra! small
    have eq := pref q ql small
    have oldP : X.take (q+1) <+: L := by
      dsimp only [X]; rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
    have newP : X.take (q+1) <+: outW X := by
      apply List.IsPrefix.trans _ preC
      rw [show X.take (q+1)=(X.take q₀).take (q+1) by rw [List.take_take,Nat.min_eq_left (by omega)]]
      exact List.take_prefix _ _
    have cap := oldcut _ oldP newP
    simp only [X,List.length_take,List.length_append] at cap
    omega
  have ht : 0 < (turnedX T X).length := by
    by_contra! z
    have eq := ad.2.2.2.1 (Nat.eq_zero_of_le_zero z)
    simp only [List.length_append] at eq
    omega
  let x := (turnedX T X).getD 0 0
  have xt : x ∈ turnedX T X := CertP.getD_mem ht
  have xl := win x xt
  obtain ⟨Rest,wg,free⟩ := canRw_GD T ax H scan ad ht
  have xlen : (X.take q₀).length=q₀ := by simp only [X,List.length_take,List.length_append]; omega
  have oldP : X.take q₀ <+: L := by
    dsimp only [X]; rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
  have gs := oldcut _ oldP preC
  have rm := start ht
  have q₀X : q₀ ≤ X.length := by dsimp [X]; simp only [List.length_append]; omega
  have eqRm : CertP.remPos X q₀ Bk 0 = q₀+(Bk 0).D.length := by
    unfold CertP.remPos; rw [GapMid.altLen_zero _ _ _ q₀X]
  change E x ≤ CertP.remPos X q₀ Bk 0 at rm
  rw [eqRm,← xlen] at rm
  obtain ⟨z₀,o₀⟩ := OccAt.of_label ax hr.canR (corr.mem x xl).2
  have before := first_le_shift T ax wg free (gs.trans pst.le) rm first o₀
  have ord (i j) (il : Lv i) (jl : Lv j) (hh : E i < E j) : i<j := by
    by_contra! le
    rcases le.lt_or_eq with lt | rfl
    · exact (Nat.not_lt_of_ge hh.le) (corr.mono j i jl il lt)
    · omega
  have xy := ord x y xl yl (before.trans_lt py)
  have yq' := ord y q yl ql yq
  obtain ⟨kind,seq,σ,hc,head,mem⟩ := old_winner_reaches T dec hT odd hn scan old xt
    (corr.mem y yl).1 xy yq' o ha hf big room
  have sort := TState.ofWord_sorted ax H
  have ss := sort.sublist hc.common.consecutive.sublist
  have two := hc.common.two
  have fin := le_pt_last ss mem
  obtain ⟨j,jb,ej⟩ := exists_pt_of_between hc.common.consecutive sort (by omega) (corr.mem y yl).1
    (by rw [pt_of_get head]; omega) (by omega)
  have zero := pt_of_get head
  have jpos : 0<j := by
    by_contra! e
    have e' : j=0 := by omega
    rw [e',zero] at ej
    omega
  have jlast : j<seq.length-1 := by
    by_contra! e
    have e' : j=seq.length-1 := by omega
    rw [e'] at ej
    omega
  obtain ⟨kind',seq',σ',HW,hc',map⟩ := transport ht kind seq σ hc head (Or.inl (by omega))
  have sort' := (TState.ofWord_sorted ax HW).sublist hc'.common.consecutive.sublist
  have result (fh : pt seq' 0=E x) (em : E q ∈ seq') : ZoneSide T (outW X) st (E q) :=
    ⟨X.take q₀,(Bk 0).D,Rest,kind',seq',σ',wg,free,gs,HW,hc',fh ▸ rm,le_pt_last sort' em⟩
  rcases map with ⟨pre,_⟩ | ⟨pre,_,three,no⟩
  · exact result (CertM.pt_zero_of_prefix head pre) (pre.subset (List.mem_map_of_mem mem))
  · have hd : seq.dropLast[0]?=some x := by
      rw [List.getElem?_dropLast]; simp [show 0<seq.length-1 by omega,head]
    have last : seq.getLast? = some (pt seq (seq.length-1)) := by
      rw [List.getLast?_eq_getElem?]; exact get_pt (by omega)
    have sub : q ∈ seq.dropLast := by
      have de := List.dropLast_append_getLast? (pt seq (seq.length-1)) last
      rw [← de,List.mem_append,List.mem_singleton] at mem
      exact mem.resolve_right (fun eq => no (eq ▸ ql))
    exact result (CertM.pt_zero_of_prefix hd pre) (pre.subset (List.mem_map_of_mem sub))

end BurnsideOdd.CountEleven
