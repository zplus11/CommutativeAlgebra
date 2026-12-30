(* ::Package:: *)

(* ::Section:: *)
(*Package Header*)


BeginPackage["Taggar`CommutativeAlgebra`"];


HilbertPolynomial;
HilbertSeries;
Ideal;
IdealElementQ;
IdealElimination;
IdealGenerators;
IdealIntersection;
IdealQuotient;
IdealSaturation;
IdealVariables;
KrullDimension;
RingHomomorphism;
RingHomomorphismKernel;
RingHomomorphismImage;
RingHomomorphismPreimage;
SubidealQ;


RadicalMembership;


Begin["`Private`"];


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Internal helpers*)


$options =
	{Modulus -> 0, CoefficientDomain -> Automatic};


getMeta[head_, opts___] :=
	Module[
		{mod, dom},
		
		mod = OptionValue[head, {opts}, Modulus];
		dom = OptionValue[head, {opts}, CoefficientDomain];
		Which[
			\[Not] (mod === 0 \[Or] (IntegerQ[mod] \[And] mod > 1 \[And] PrimeQ[mod])),
				Message[Ideal::InvalidModulo, mod]; $Failed,
			\[Not] MemberQ[{Automatic, Integers, Rationals, RationalFunctions}, dom],
				Message[Ideal::InvalidDomain, dom]; $Failed,
			True,
				<|Modulus -> mod, CoefficientDomain -> dom|>]]


opt[meta_Association] :=
	Sequence[
		Modulus -> meta[Modulus],
		CoefficientDomain -> meta[CoefficientDomain]]


normalise[gens_List, vars_List, meta_Association] :=
	Module[
		{clean, gb},
		
		clean = DeleteCases[Expand[gens], 0];

		If[clean === {},
			Return[Ideal[{}, vars]]];

		gb = GroebnerBasis[clean, vars,
			MonomialOrder -> DegreeReverseLexicographic,
			Evaluate[opt[meta]]];

		(* over Integers a constant need not be a unit *)
		If[meta[CoefficientDomain] =!= Integers \[And]
				AnyTrue[gb, # =!= 0 && Variables[#] === {} &],
			gb = {1}];

		Ideal[gb, vars]]


eliminate[polys_List, keep_List, elim_List, meta_Association] :=
	Module[
		{clean = DeleteCases[Expand[polys], 0]},
		
		Which[
			clean === {},
				{},
			elim === {},
				clean,
			keep === {},
				Select[IdealGenerators @ normalise[clean, elim, meta],
					FreeQ[#, Alternatives @@ elim] &],
			True,
				GroebnerBasis[clean, keep, elim,
					MonomialOrder -> EliminationOrder,
					Evaluate[opt[meta]]]]]


saturate[gens_List, vars_List, f_, meta_Association] :=
	Module[
		{t = Unique["sat$"]},
		
		normalise[eliminate[
			Append[gens, 1 - t*f], vars, {t}, meta],
			vars, meta]]


minimal[{}] :=
	{}
minimal[exps_List] :=
	Module[
		{sorted = DeleteDuplicates[exps], keep = {}},
		
		(* sort by total degree and then lexo *)
		Do[
			If[NoneTrue[keep, AllTrue[e - #, NonNegative] &],
				AppendTo[keep, e]],
			{e, sorted}];
		
		keep]


hilnum[{}, n_Integer, t_] :=
	1
hilnum[exps_List, n_Integer, t_] /;
	MemberQ[exps, ConstantArray[0, n]] :=
		0
hilnum[exps_List, n_Integer, t_] :=
	Module[
		{counts, pivot, sub, quot},
		
		counts = Total[Unitize[exps]];
		pivot = First @ Ordering[counts, -1];
		sub = Delete[#, pivot]& /@ Select[exps, #[[pivot]] == 0 &];
		quot = minimal[MapAt[Max[# - 1, 0] &, #, pivot]& /@ exps];
		
		Expand[(1 - t) hilnum[sub, n - 1, t] +
			t hilnum[quot, n, t]]]


hildat[Ideal[g_List, vars_List], meta_Association] :=
	Module[
		{t, n, lm, exps, num, m = 0, gens},
		gens = IdealGenerators @ normalise[g, vars, meta];
		
		If[gens === {1},
			Return[{0, 0, t}]];
		
		n = Length[vars];
		If[gens === {},
			Return[{1, n, t}]];
		
		lm = First[MonomialList[#, vars, "DegreeReverseLexicographic"]] & /@
			gens;
		exps = minimal[Exponent[#, vars] & /@ lm];
		num = hilnum[exps, n, t];
		While[num =!= 0 \[And] (num /. t -> 1) === 0,
			num = Expand @ PolynomialQuotient[num, 1 - t, t];
			m++];
		
		{num, n - m, t}]


intersect[Ideal[g1_List, vars1_List], Ideal[g2_List, vars2_List], meta_Association] :=
	Module[
		{t, gb},
		
		(* both must be compatible *)
		If[vars1 =!= vars2,
			Return[$Failed]];

		Which[
			g1 === {} \[Or] g2 === {},
				Ideal[{}, vars1],
			g1 === {1},
				Ideal[g2, vars1],
			g2 === {1},
				Ideal[g1, vars1],
			True,
				t = Unique["tag$"];
				normalise[eliminate[
					Join[t*g1, (1 - t)*g2], vars1, {t}, meta],
					vars1, meta]]]


quotient[Ideal[gens_List, vars_List], f_, meta_Association] :=
	Module[
		{inter, qgens},
		
		(* f may vanish modulo p *)
		If[IdealGenerators @ normalise[{f}, vars, meta] === {},
			Return[Ideal[{1}, vars]]];
		If[gens === {1},
			Return[Ideal[{1}, vars]]];
		If[gens === {},
			Return[Ideal[{}, vars]]];
		
		inter = intersect[
			Ideal[gens, vars],
			normalise[{f}, vars, meta],
			meta];
		qgens = First[First[PolynomialReduce[#, {f}, vars,
					Evaluate[opt[meta]]]]] & /@
			First[inter];
		
		normalise[qgens, vars, meta]]


(* ::Subsection:: *)
(*API*)


(* ::Subsubsection:: *)
(*Base*)


Ideal // ClearAll;
SyntaxInformation[Ideal] =
	{"ArgumentsPattern" -> {_, _.},
	 "LocalVariables" -> {"Solve", {2, 2}}};
Ideal::usage =
	"Ideal[generators, variables] represents the ideal on generators and variables.";
Ideal::InvalidModulo =
	"Modulus -> `1` must be 0 or a prime.";
Ideal::InvalidDomain =
	"Unsupported CoefficientDomain -> `1`.";
Ideal[gens_List] :=
	Ideal[gens, Variables[gens]]


IdealGenerators // ClearAll;
IdealGenerators::usage =
	"IdealGenerators[ideal] returns the generators of ideal.";
IdealGenerators[Ideal[gens_List, _List]] := gens


IdealVariables // ClearAll;
IdealVariables::usage =
	"IdealVariables[ideal] returns the associated variables of ideal.";
IdealVariables[Ideal[_List, vars_List]] := vars


IdealElementQ // ClearAll;
RadicalMembership // ClearAll;
Options[IdealElementQ] =
	Append[$options, RadicalMembership -> False];
IdealElementQ::usage =
	"IdealElementQ[ideal, f] checks whether f belongs to ideal.";
RadicalMembership::usage =
	"RadicalMembership is an option for checking radical membership in ideals.";
IdealElementQ[
	Ideal[gens_List, vars_List],
	f_,
	opts : OptionsPattern[]] :=
		Module[
			{meta, t, gb},
			
			meta = getMeta[IdealElementQ, opts];
			If[meta === $Failed, Return[$Failed]];
		
			If[gens === {1} \[Or] Expand[f] === 0, Return[True]];
			If[gens === {}, Return[False]];

			(* if radical membership *)
			If[TrueQ[OptionValue[RadicalMembership]],
				Return[First @ saturate[gens, vars, f, meta] === {1}]];
		
			(* otherwise *)
			Last[
				PolynomialReduce[
					f, First[normalise[gens, vars, meta]], vars,
					MonomialOrder -> DegreeReverseLexicographic,
					Evaluate[opt[meta]]]] === 0]


SubidealQ // ClearAll;
Options[SubidealQ] =
	$options;
SubidealQ::usage =
	"SubidealQ[ideal, sub] checks if sub is a subideal of ideal.";
SubidealQ[ideal_Ideal, subideal_Ideal, opts : OptionsPattern[]] :=
	If[getMeta[SubidealQ, opts] === $Failed,
		$Failed,
		AllTrue[IdealGenerators[subideal],
			IdealElementQ[ideal, #, opts] &]]


(* ::Subsubsection:: *)
(*Constructions*)


IdealIntersection // ClearAll;
Options[IdealIntersection] =
	$options;
IdealIntersection::usage =
	"IdealIntersection[ideals] gives the intersection of ideals.";
IdealIntersection[ideal_Ideal, opts : OptionsPattern[]] :=
	If[getMeta[IdealIntersection, opts] === $Failed,
		$Failed,
		ideal]
IdealIntersection[ideal1_Ideal, ideals__Ideal, opts : OptionsPattern[]] :=
	With[{meta = getMeta[IdealIntersection, opts]},
		If[meta === $Failed,
			$Failed,
			Fold[intersect[#1, #2, meta] &, ideal1, {ideals}]]]


IdealQuotient // ClearAll;
Options[IdealQuotient] =
	$options;
IdealQuotient::usage =
	"IdealQuotient[ideal, subideal] quotients the ideal by subideal.";
IdealQuotient[ideal_Ideal, Ideal[g_List, _List], opts : OptionsPattern[]] :=
	With[{meta = getMeta[IdealQuotient, opts]},
		Which[
			meta === $Failed,
				$Failed,
			g === {},
				Ideal[{1}, IdealVariables[ideal]],
			g === {1},
				ideal,
			True,
				Fold[intersect[#1, #2, meta] &,
					quotient[ideal, #, meta] & /@ g]]]
IdealQuotient[ideal_Ideal, f_, opts : OptionsPattern[]] :=
	With[{meta = getMeta[IdealQuotient, opts]},
		If[meta === $Failed,
			$Failed,
			quotient[ideal, f, meta]]]


IdealSaturation // ClearAll;
Options[IdealSaturation] =
	$options;
IdealSaturation::usage =
	"IdealSaturation[ideal, f] returns the saturation of ideal by f.";
IdealSaturation[ideal_Ideal, Ideal[g_List, _List], opts : OptionsPattern[]] :=
	With[{meta = getMeta[IdealSaturation, opts]},
		Which[
			meta === $Failed,
				$Failed,
			g === {},
				Ideal[{1}, IdealVariables[ideal]],
			g === {1},
				ideal,
			True,
				Fold[intersect[#1, #2, meta] &,
					IdealSaturation[ideal, #, opts] & /@ g]]]
IdealSaturation[Ideal[gens_List, vars_List], f_, opts : OptionsPattern[]] :=
	Module[
		{meta, t, gb},
		
		meta = getMeta[IdealSaturation, opts];
		If[meta === $Failed, Return[$Failed]];
		
		If[Expand[f] === 0 \[Or] gens === {1},
			Return[Ideal[{1}, vars]]];
		If[gens === {},
			Return[Ideal[{}, vars]]];
			
		saturate[gens, vars, f, meta]]


IdealElimination // ClearAll;
Options[IdealElimination] =
	$options;
IdealElimination::usage =
	"IdealElimination[ideal, vars] eliminates vars from ideal.";
IdealElimination[ideal_Ideal, elims_List, opts : OptionsPattern[]] :=
	Module[
		{meta, keep, drop, gb},
		
		meta = getMeta[IdealElimination, opts];
		If[meta === $Failed,
			Return[$Failed]];
		drop = Select[IdealVariables[ideal], MemberQ[elims, #] &];
		keep = Select[IdealVariables[ideal], \[Not] MemberQ[elims, #] &];
		gb = eliminate[IdealGenerators[ideal], keep, drop, meta];
		
		If[keep === {},
			Ideal[gb, {}],
			normalise[gb, keep, meta]]]
IdealElimination[ideal_Ideal, x_Symbol, opts : OptionsPattern[]] :=
	IdealElimination[ideal, {x}, opts]


(* ::Subsubsection:: *)
(*Invariants*)


HilbertSeries // ClearAll;
Options[HilbertSeries] =
	$options;
HilbertSeries::usage =
	"HilbertSeries[ideal, t] calculates the Hilbert series of t in ideal.";
HilbertSeries[ideal_Ideal, t_, opts : OptionsPattern[]] :=
	Module[
		{meta, num, k, tVar},
		
		meta = getMeta[HilbertSeries, opts];
		If[meta === $Failed, Return[$Failed]];
		
		{num, k, tVar} = hildat[ideal, meta];
		Factor[(num /. tVar -> t) / (1 - t)^k]]


KrullDimension // ClearAll;
Options[KrullDimension] =
	$options;
KrullDimension::usage =
	"KrullDimension[ideal] gives the Krull dimension of ideal.";
KrullDimension[ideal_Ideal, opts : OptionsPattern[]] :=
	Module[
		{meta, num, k, tVar},
		
		meta = getMeta[KrullDimension, opts];
		If[meta === $Failed, Return[$Failed]];
		
		{num, k, tVar} = hildat[ideal, meta];
		If[num === 0, -1, k]]


HilbertPolynomial // ClearAll;
Options[HilbertPolynomial] =
	$options;
HilbertPolynomial::usage =
	"HilbertPolynomial[ideal, d] gives the Hilbert polynomial of ideal in d.";
HilbertPolynomial[ideal_Ideal, d_, opts : OptionsPattern[]] :=
	Module[
		{meta, num, k, tVar, coeffs},
		
		meta = getMeta[HilbertPolynomial, opts];
		If[meta === $Failed, Return[$Failed]];
		
		{num, k, tVar} = hildat[ideal, meta];
		If[k <= 0,
			Return[0]];
		coeffs = CoefficientList[num, tVar];
		Expand @ Sum[
			coeffs[[j]] * Binomial[d - (j - 1) + k - 1, k - 1],
			{j, Length[coeffs]}]]


(* ::Subsubsection:: *)
(*Ring homomorphisms*)


RingHomomorphism // ClearAll;
SyntaxInformation[RingHomomorphism] =
	{"ArgumentsPattern" -> {_, _.},
	 "LocalVariables" -> {"Solve", {2, 2}}};
RingHomomorphism::usage =
	"RingHomomorphism[rules, variables] represents the ring homomorphism specified by rules into k[variables].";
RingHomomorphism[Association[rs : (_Rule ...)], variables_List] :=
	RingHomomorphism[{rs}, variables]
RingHomomorphism[Association[rs : (_Rule ...)]] :=
	RingHomomorphism[{rs}]
RingHomomorphism[rules_List] :=
	RingHomomorphism[rules, Variables[rules[[All, 2]]]]


(* ::Text:: *)
(*Some internal retrievers:*)


rhRules[RingHomomorphism[rules_List, _List]] :=
	rules
rhVariables[RingHomomorphism[_List, variables_List]] :=
	variables


RingHomomorphismKernel // ClearAll;
RingHomomorphismKernel::usage =
	"RingHomomorphismKernel[phi] finds the kernel of the ring homomorphism phi.";
RingHomomorphismKernel[phi_RingHomomorphism, opts : OptionsPattern[]] :=
	Module[
		{xs, ys, ts, images},
		
		xs = rhVariables[phi];
		ys = rhRules[phi][[All, 1]];
		
		(* fresh copies of target variables, so both rings may share names *)
		ts = Table[Unique["rh$"], Length[xs]];
		images = rhRules[phi][[All, 2]] /. Thread[xs -> ts];
		
		IdealElimination[
			Ideal[ys - images, Join[ts, ys]], ts, opts]]


RingHomomorphismImage // ClearAll;
Options[RingHomomorphismImage] =
	$options;
RingHomomorphismImage::usage =
	"RingHomomorphismImage[phi, ideal] gives the ideal generated by the image of ideal under phi.";
RingHomomorphismImage[phi_RingHomomorphism, ideal_Ideal,
	opts : OptionsPattern[]] :=
		With[{meta = getMeta[RingHomomorphismImage, opts]},
			If[meta === $Failed,
				$Failed,
				normalise[
					IdealGenerators[ideal] /. rhRules[phi],
					rhVariables[phi], meta]]]


RingHomomorphismPreimage // ClearAll;
Options[RingHomomorphismPreimage] =
	$options;
RingHomomorphismPreimage::usage =
	"RingHomomorphismPreimage[phi, ideal] gives the preimage of ideal under phi.";
RingHomomorphismPreimage[phi_RingHomomorphism, ideal_Ideal,
	opts : OptionsPattern[]] :=
		Module[
			{xs, ys, ts, sub, images},
			
			xs = rhVariables[phi];
			ys = rhRules[phi][[All, 1]];
			ts = Table[Unique["rh$"], Length[xs]];
			sub = Thread[xs -> ts];
			images = rhRules[phi][[All, 2]] /. sub;
			
			IdealElimination[
				Ideal[
					Join[IdealGenerators[ideal] /. sub, ys - images],
					Join[ts, ys]],
				ts, opts]] /;
					SubsetQ[rhVariables[phi], IdealVariables[ideal]]


(* ::Section::Closed:: *)
(*Package Footer*)


End[];
EndPackage[];
