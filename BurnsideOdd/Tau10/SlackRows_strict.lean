import BurnsideOdd.Tau10.SlackRows_near_corner
import BurnsideOdd.Tau10.UnpreparedLayout_marked
import BurnsideOdd.Tau10.InitialSide

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S47h S71c S71d GapMid Sp12U WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem strict_at_guard {X A P u S T : Wd m} {L J J' : List ℕ}
    (odd : n%2=1) (floor : 377≤n) (scan : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (can : A∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (tr : Turned s.val (tieCR s.val) X P u S) (occ : (ctxR s.val).LongOcc 53 A P u T)
    (shared : SharedEnd ((TState.ofWord (ctxR s.val) 53 X).sys (ctxR s.val))
      ((TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)) L J J' P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 53 X).labels=some q →
      ¬(TState.ofWord (ctxR s.val) 53 X).EssNonIso (ctxR s.val) P.length q) :
    let Y := (TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)
    ∃ q γ v v' B D, succOf P.length Y.labels=some q ∧ Y.Adm (thr n 10) mSeq P.length γ ∧ q∈γ ∧
      Y.Side [q] P.length v B ∧ Y.Side [] P.length v' D ∧ v.length<v'.length ∧ Y.CertR (thr n 10) mSeq P.length q true ∧
      ∃ σ z b, Y.Cfg σ ∧ q∉σ ∧ Y.Side σ q z b ∧ 95*b≤z.length := by
  classical
  let := fbOrd m
  have K := ctxR_std s.val (by decide) (by omega)
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec (k+1)) s.property.1 odd
    (by decide) floor can
  have top := (thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)).1
  obtain ⟨na,nx,ma,mx,lt⟩ := fixed_min_strict K.ax H HA top tr.1 occ shared iso fixed tr.2
  obtain ⟨q,γ,x,y,B,D,sq,ad,on,sx,sy,bx,by'⟩ := fixed_successor_shortens shared.symm
    (fun q sq ess => (iso q sq ess).elim) mx lt ma.1
  have ax := HA.sysAx K.ax
  have mem := succOf_mem_self _ sq
  obtain ⟨v,b,sv⟩ := ax.exists_side mem (List.nodup_singleton q)
  obtain ⟨v',d,sv'⟩ := ax.exists_side mem List.nodup_nil
  have add := bare_shortening ax (TState.ofWord_sorted K.ax HA) sq ad on sx sy sv sv'
  have cert := ((ad.2.2.2.1 q sq).1 on).2
  refine ⟨q,γ,v,v',b,d,sq,ad,on,sv,sv',by omega,cert,?_⟩
  by_contra! small
  exact BurnsideOdd.TenRows.RowConstruction.Threshold.short_successor_uncertified10 floor ax (HA.sysQuant K.ax) (succOf_mem _ sq)
    (fun σ cf off z b site => small σ z b cf off site) cert

def Interveners {α : Type*} (C : RankCtx α) (X : List α) (z endGuard f : ℕ) : Prop :=
  (∀ i u a, OccAt C 53 X i u → z < i → i < f → a∈C.Root → FracPower a u → 53*a.length≤u.length → i < endGuard ∧ u.length<54*a.length) ∧
  (∀ i j u v, OccAt C 53 X i u → OccAt C 53 X j v → z < i → i < f → z < j → j < f → i=j)

private theorem gap_interveners {X u v : Wd m} {i f : ℕ} (ax : (ctxR s.val).Axioms)
    (guard : OccAt (ctxR s.val) 53 X i u) (seam : OccAt (ctxR s.val) 53 X f v)
    (bf : i+u.length≤f) (sh : S47.Short (ctxR s.val) 32 (seg X (i+u.length) f)) :
    Interveners (ctxR s.val) X i (i+u.length) f := by
  have band : S47.Short (ctxR s.val) 32 (S71b.win X (i+u.length) (f-(i+u.length))) := by
    simpa only [seg,List.drop_take,S71b.win] using sh
  exact ⟨fun j h a site l r ha frac big => by
    have b := intervening_high ax guard site seam l r bf band ha frac big
    exact ⟨b.1,b.2.2.2⟩,
    fun _ _ _ _ si sj li ri lj rj => intervening_unique ax guard seam bf band si sj li ri lj rj⟩

theorem anchor_contradiction {X A W P u S T F U R b a z : Wd m} {g : ℕ} {L J J' : List ℕ}
    (odd : n%2=1) (floor : 377≤n) (scan : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115))
    (can : A∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (tr : Turned s.val (tieCR s.val) X P u S) (guard : (ctxR s.val).LongOcc 53 A P u T)
    (shared : SharedEnd ((TState.ofWord (ctxR s.val) 53 X).sys (ctxR s.val))
      ((TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)) L J J' P.length)
    (iso : ∀ q, succOf P.length (TState.ofWord (ctxR s.val) 53 X).labels=some q →
      ¬(TState.ofWord (ctxR s.val) 53 X).EssNonIso (ctxR s.val) P.length q)
    (turn : TurnG (ctxR s.val) A W F U R a b) (comp : (ctxR s.val).IsCompl a U b)
    (seam : (ctxR s.val).LongOcc 53 A F U R) (guardW : OccAt (ctxR s.val) 53 W P.length u)
    (siteW : OccAt (ctxR s.val) 53 W g z) (be : P.length+u.length≤F.length) (wEnd : P.length+u.length≤g)
    (gapA : S47.Short (ctxR s.val) 32 (seg A (P.length+u.length) F.length))
    (gapW : S47.Short (ctxR s.val) 32 (seg W (P.length+u.length) g)) : False := by
  let C := ctxR s.val
  let st := TState.ofWord C 53 A
  let K := ctxR_std s.val (by decide) (by omega)
  obtain ⟨i,_,v,v',d,d',si,_,_,sv,sv',lt,_,σ,x,p,cfg,off,rd,big⟩ :=
    strict_at_guard odd floor scan can tr guard shared iso
  obtain ⟨H,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val (s.val.dec (k+1)) s.property.1 odd
    (by decide) floor can
  have ba := gap_interveners K.ax ⟨P,T,guard,rfl⟩ ⟨F,R,seam,rfl⟩ be gapA
  have bw := gap_interveners K.ax guardW siteW wEnd gapW
  have guPos : 0<u.length := by
    obtain ⟨c,hc,fc,big⟩ := guard.2.2
    have pos := (K.ax.root_primitive _ hc).length_pos
    omega
  have le := L510.succOf_le _ (TState.ofWord_sorted K.ax H) si (TState.ofWord_occ_of_long K.ax H seam).1
    (show P.length<F.length by omega)
  have nd := TState.ofWord_nodup K.ax H
  have ord := TState.ofWord_sorted K.ax H
  have inv := TState.ofWord_invG K.ax H
  have bound := TState.ofWord_bounded K.ax H
  have earlier := ofWord_succOf_lt _ ord si
  obtain ⟨du,raw⟩ := RankCtx.side_nil_of_long K.ax H guard
  change st.Side C [] P.length v' d' at sv'
  change st.Side C [i] P.length v d at sv
  have gu := (Seam5.side_unique K inv nd bound List.nodup_nil (succOf_mem_self _ si) sv' raw).1
  rcases eq_or_lt_of_le le with same|mid
  · subst i
    have one := kept_at_guard K H seam turn comp guard earlier guardW sv
    rw [one,gu] at lt;omega
  have mi := succOf_mem _ si
  obtain ⟨v₀,occ⟩ := OccAt.of_label K.ax H mi
  obtain ⟨P₀,S₀,lg,lbl⟩ := occ
  have here : OccAt C 53 A i v₀ := ⟨P₀,S₀,lg,lbl⟩
  obtain ⟨c,hc,fc,gc⟩ := lg.2.2
  have prices := ba.1 i v₀ c here earlier mid hc fc gc
  have fmem := (TState.ofWord_occ_of_long K.ax H seam).1
  have next : succOf i st.labels=some F.length := by
    apply ofWord_succOf_of_sorted _ ord mi fmem mid
    intro j mj ij
    by_contra! jf
    obtain ⟨vⱼ,oj⟩ := OccAt.of_label K.ax H mj
    have eq := ba.2 i j v₀ vⱼ here oj earlier mid (earlier.trans ij) jf
    omega
  have no (t D) (sr : st.Side C [] i t D) : t.length<54*D := by
    obtain ⟨_,xx,kk,yy,bb,eq,oc⟩ := TState.ofWord_occ_of_long K.ax H lg
    have raw : st.Side C [] i v₀ bb.length := (TState.side_of_not_mem (by simp)).mpr
      ⟨P₀,xx,kk,yy,S₀,bb,lbl ▸ oc,eq,rfl⟩
    obtain ⟨rfl,rfl⟩ := Seam5.side_unique K inv nd bound List.nodup_nil mi sr raw
    have fr := occAux_data _ _ _ oc
    have per := K.ax.root_length_eq hc fr.2.1 fc (eq ▸ fr.2.2.1) (by change 11*c.length≤t.length;omega)
    omega
  have on (t D) (sr : st.Side C [F.length] i t D) : t.length<54*D := by
    have sub : st.Side C [F.length] P₀.length t D := lbl ▸ sr
    obtain ⟨suffix,c',txt,mx,hr,frac,sz⟩ := kept_at_start K H seam turn comp lg (lbl ▸ mid) sub
    by_cases tall : 53*c'.length≤t.length
    · have survives : OccAt C 53 W i t := ⟨P₀,suffix,⟨txt,mx,c',hr,frac,tall⟩,lbl⟩
      exact sz ▸ (bw.1 i t c' survives earlier (prices.1.trans_le wEnd) hr frac tall).2
    · omega
  have small := kept_under75 floor H si next no on σ cfg off x p rd
  omega

theorem no_forward (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) : False := by
  obtain ⟨P,u,S,T,W₀,J,J',tr,ga,shared,bf,side,iso⟩ := forward_isolated r key odd floor h fw
  obtain ⟨U,R,b,W,g,z,t,cp,se,ow,bw,ia,iw,ba,bw'⟩ := forward_bands r key odd floor h fw bf side
  have nx := (RowConstruction.arm_prefixes r.a false).1
  change r.a.p.near <+: r.a.cuts.X at nx
  have nw := (List.prefix_append r.a.p.near r.a.p.side₁).trans bw
  obtain ⟨R',ew,mw⟩ := L510.maxOcc_prefix_transfer nx nw tr.1.1 tr.1.2.1 (bf.trans_lt (interior_visible r key).1)
  exact anchor_contradiction odd floor (EqualityRows.scanX r.a.cuts) r.a.ops.fixedA tr ga shared iso t cp se
    ⟨P,R',⟨ew,mw,tr.1.2.2⟩,rfl⟩ ow ia iw ba bw'

theorem only_ordinary (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) : ∃ h, Ordinary r h := by
  obtain ⟨h,o|f⟩ := spellings r key
  · exact ⟨h,o⟩
  · exact (no_forward r key odd floor h f).elim

end BurnsideOdd.TenRows.SlackRows
