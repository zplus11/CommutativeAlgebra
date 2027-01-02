## Commutative Algebra

<img align="left" src="Media/Headline.svg" width="150"> `Taggar/CommutativeAlgebra` provides tools for computing with ideals in polynomial rings, relying on Gröbner bases. An ideal is defined once using its generators, variables and coefficient settings, and can then be passed directly to other functions. You can test ideal and radical membership and containment, form intersections, quotients and saturations, and compute invariants such as the Krull dimension, Hilbert series and Hilbert polynomial. Computations work over the rationals and over prime fields, with applications in algebraic geometry, geometric theorem proving, combinatorics and polynomial system solving

On Wolfram Paclet Repository: https://resources.wolframcloud.com/PacletRepository/resources/Taggar/CommutativeAlgebra/.

## Installation

Install using the paclet repository:

```mathematica
PacletInstall["Taggar/CommutativeAlgebra"]
(* load in current session *)
<<Taggar`CommutativeAlgebra`
```

## Usage

Define an ideal:

```mathematica
In[]:= ideal = Ideal[{y - x^2, z - x^3}, {x, y, z}]
Out[]= Ideal[{-x^2 + y, -x^3 + z}, {x, y, z}]
```

Retrieve the basis and the variables:

```mathematica
In[]:= {IdealGenerators[ideal], IdealVariables[ideal]}
Out[]= {{-x^2 + y, -x^3 + z}, {x, y, z}
```

Combine and separate geometric objects:

```mathematica
In[]:= axes = IdealIntersection[Ideal[{y, z}, {x, y, z}], Ideal[{x, z}, {x, y, z}], Ideal[{x, y}, {x, y, z}]]
Out[]= Ideal[{y z, x z, x y}, {x, y, z}]

In[]:= IdealQuotient[axes, Ideal[{y, z}, {x, y, z}]]
Out[]= Ideal[{x, y z}, {x, y, z}]
```

Intersect over finite fields or parametric domains:

```mathematica
In[]:= two = Ideal[{2 x}, {x}];
In[]:= three = Ideal[{3 x}, {x}];
In[]:= IdealIntersection[two, three, CoefficientDomain -> Integers]
Out[]= Ideal[{6 x}, {x}]
```

Compare with:

```mathematica
In[]:= IdealIntersection[two, three]
Out[]= Ideal[{x}, {x}]
```

Define a ring homomorphism:

```mathematica
In[]:= phi = RingHomomorphism[{a -> s + t, b -> s^2 + t^2}, {s, t}];
```

Find its kernel, or images/preimages under it:

```mathematica
In[]:= RingHomomorphismKernel[phi]
Out[]:= Ideal[{}, {a, b}]

In[]:= RingHomomorphismPreimage[phi, Ideal[{s t}, {s, t}]]
Out[]= Ideal[{a^2 - b}, {a, b}]

In[]:= RingHomomorphismImage[phi, %]
Out[]:= Ideal[{s t}, {s, t}]
```

For a full view of the documentation, see https://resources.wolframcloud.com/PacletRepository/resources/Taggar/CommutativeAlgebra/.

## Version log

**Version 1.2.0,** *on 1 January, 2027* &mdash; Ring homomorphisms (supporting kernels, ideal images, ideal preimages). [log](https://github.com/zplus11/CommutativeAlgebra/compare/v1.1.0...v1.2.0)

**v1.1.0,** *on 28 December, 2026* &mdash; Design refactor; now input data is not normalised immediately; options like `Modulus` and `CoefficientDomain` are now taken away from `Ideal` and are to be provided separately to each function. [log](https://github.com/zplus11/CommutativeAlgebra/compare/v1.0.0...v1.1.0)

**v1.0.0,** *on 24 December, 2026* &mdash; First release. [log](https://github.com/zplus11/CommutativeAlgebra/compare/v0.0.1...v1.0.0)

**v0.0.1,** *on 23 December, 2026* &mdash; Initial upload with some documentation.

## License

Licensed under MIT. See [LICENSE](LICENSE).
